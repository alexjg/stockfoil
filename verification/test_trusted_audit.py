#!/usr/bin/env python3
"""Regression checks for the trust-boundary guardrail."""
import shutil
import tempfile
import unittest
from pathlib import Path
from check_trusted import ROOT, PUBLIC_API_WIRING, BLAKE3_DEPENDENCIES, audit


class TrustAudit(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        for name in ['verification', 'stockfoil/src']:
            shutil.copytree(ROOT / name, self.root / name, ignore=shutil.ignore_patterns("target", "__pycache__"))
        for name in PUBLIC_API_WIRING | BLAKE3_DEPENDENCIES:
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, self.root / name)

    def test_current_manifest(self):
        self.assertEqual(audit(self.root), 65)

    def test_even_reviewed_crypto_pins_must_match_native_versions(self):
        import json,hashlib
        path=self.root / 'verification/deps/Cargo.lock'
        original=path.read_text()
        anchor='name = "ed25519-dalek"\nversion = "2.2.0"'
        self.assertIn(anchor,original)
        path.write_text(original.replace(anchor,'name = "ed25519-dalek"\nversion = "0.0.0"'))
        for manifest in ['trusted_blake3.json','trusted_ed25519.json','trusted_hexane.json']:
            p=self.root / 'verification' / manifest
            data=json.loads(p.read_text())
            for item in data.values(): item['dependencies']['verification/deps/Cargo.lock']=hashlib.sha256(path.read_bytes()).hexdigest()
            p.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError,'Library dependency not matched'): audit(self.root)

    def test_even_reviewed_hexane_pins_must_match_native_versions(self):
        import json,hashlib
        path=self.root / 'verification/deps/Cargo.lock';original=path.read_text();anchor='name = "hexane"\nversion = "1.0.0-alpha.5"'
        self.assertIn(anchor,original);path.write_text(original.replace(anchor,'name = "hexane"\nversion = "0.0.0"'))
        for manifest in ['trusted_blake3.json','trusted_ed25519.json','trusted_hexane.json']:
            p=self.root / 'verification' / manifest;data=json.loads(p.read_text())
            for item in data.values():item['dependencies']['verification/deps/Cargo.lock']=hashlib.sha256(path.read_bytes()).hexdigest()
            p.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError,'Library dependency not matched'):audit(self.root)

    def test_changed_hexane_adapter_is_rejected(self):
        path=self.root / 'stockfoil/src/trusted/hexane_boundary.rs'
        original=path.read_text();anchor='RleLoadIter::new(bytes,1024)'
        self.assertIn(anchor,original);path.write_text(original.replace(anchor,'RleLoadIter::new(bytes,0)'))
        with self.assertRaisesRegex(ValueError,'Trusted Hexane boundary changed'):audit(self.root)

    def test_changed_hexane_contract_vocabulary_is_rejected(self):
        path=self.root / 'stockfoil/src/trusted/hexane_model.rs'
        path.write_text(path.read_text().replace('c.count >= 2','c.count >= 1'))
        with self.assertRaisesRegex(ValueError,'Pinned Hexane dependency changed'):audit(self.root)

    def test_hexane_dependency_manifest_cannot_omit_pins(self):
        import json
        path=self.root / 'verification/trusted_hexane.json';data=json.loads(path.read_text())
        data['stockfoil/src/trusted/hexane_boundary.rs']['dependencies'].pop('Cargo.lock')
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError,'Hexane dependency allowlist changed'):audit(self.root)

    def test_checked_column_application_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/wire/columns.rs'
        for anchor in ['fn skip_values', 'fn read_header', 'pub(crate) fn preflight', 'pub(crate) fn read_integers', 'pub(crate) fn read_booleans']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_stockfoil_column_policy_cannot_be_assumed(self):
        path=self.root / 'stockfoil/src/wire/verus_proofs/column_model.rs'
        path.write_text(path.read_text().replace('pub open spec fn step(', '#[verifier::external_body]\npub open spec fn step('))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_native_columns_cannot_bypass_checked_readers(self):
        path = self.root / 'stockfoil/src/wire/mod.rs'
        original = path.read_text()
        anchor = 'header::decode_header('
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'unchecked_columns::decode_header('))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_complete_header_logic_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/wire/header.rs'
        for anchor in ['fn envelope(', 'fn boundary(', 'fn authors(', 'fn external(', 'fn prefix(', 'fn columns(', 'fn parent_step(', 'fn parents(', 'fn members(', 'fn rows(', 'fn evidence(', 'fn decode_header(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_header_interpretation_cannot_be_assumed(self):
        path=self.root / 'stockfoil/src/wire/verus_proofs/header_model.rs';anchor='pub(crate) open spec fn decode('
        original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_public_header_wrapper_must_forward_actual_expected_format(self):
        path=self.root / 'stockfoil/src/wire/mod.rs';anchor='expected.as_str().as_bytes()'
        original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'&[]'))
        with self.assertRaisesRegex(ValueError,'Public API wiring changed'):audit(self.root)

    def test_utf8_boundary_cannot_invert_std_result(self):
        path=self.root / 'stockfoil/src/trusted/stdlib.rs';anchor='std::str::from_utf8(bytes).is_ok()'
        original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'std::str::from_utf8(bytes).is_err()'))
        with self.assertRaisesRegex(ValueError,'Trusted source changed'):audit(self.root)

    def test_changed_ed25519_adapter_is_rejected(self):
        path=self.root / 'stockfoil/src/trusted/ed25519_boundary.rs'
        original=path.read_text()
        path.write_text(original.replace('.verify_strict(message,','.verify(message,'))
        self.assertNotEqual(path.read_text(),original)
        with self.assertRaisesRegex(ValueError,'Trusted Ed25519 boundary changed'): audit(self.root)

    def test_ed25519_dependency_manifest_cannot_omit_pins(self):
        path=self.root / 'verification/trusted_ed25519.json'
        import json
        data=json.loads(path.read_text())
        data['stockfoil/src/trusted/ed25519_boundary.rs']['dependencies'].pop('Cargo.lock')
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError,'Ed25519 dependency allowlist changed'): audit(self.root)

    def test_signature_application_checks_cannot_be_trusted(self):
        for file,anchor in [('admission/verify/signature_check.rs','pub(crate) fn verify_signature('),
                            ('admission/verify/signature_rows.rs','pub(crate) fn check_signature_batch(')]:
            with self.subTest(file=file):
                path=self.root / 'stockfoil/src' / file
                original=path.read_text()
                self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'): audit(self.root)
                path.write_text(original)

    def test_signature_reexport_cannot_be_shadowed(self):
        path = self.root / 'stockfoil/src/lib.rs'
        anchor = 'pub use signature::Signature;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub use unchecked::Signature;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_native_verifier_cannot_bypass_shared_stream_type(self):
        path = self.root / 'stockfoil/src/admission/verify/mod.rs'
        anchor = 'pub(crate) mod verifier_stream;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub(crate) mod unchecked_verifier_stream;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_stream_result_query_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_stream.rs';anchor='    pub(crate) fn result('
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_bundle_metadata_cannot_bypass_shared_type(self):
        path = self.root / 'stockfoil/src/lib.rs'
        anchor = 'BundleMeta, FormatId, FragmentRange, ItemId, Limits, MemberShape, ParentRef, PayloadId,'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace('BundleMeta,', ''))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_stream_constructor_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_stream.rs';anchor='    pub(crate) fn new('
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_stream_finish_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_stream.rs';anchor='    pub(crate) fn finish('
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_public_limits_cannot_bypass_shared_type(self):
        path = self.root / 'stockfoil/src/lib.rs'
        anchor = 'BundleMeta, FormatId, FragmentRange, ItemId, Limits, MemberShape, ParentRef, PayloadId,'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace('Limits,', ''))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_verifier_structure_application_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_structure.rs'
        for anchor in ['pub(crate) fn check_header(', 'pub(crate) fn reachable_count(', 'pub(crate) fn check_structure(', 'pub(crate) fn begin_evidence(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_verifier_structure_graph_proofs_cannot_be_assumed(self):
        path=self.root / 'verification/verifier_structure_refinement.rs'
        for anchor in ['pub(crate) proof fn seed_covered(', 'pub(crate) proof fn count_bound(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_readiness_placement_bodies_cannot_be_trusted(self):
        for relative,anchors in [('history/publish/received_readiness.rs',['pub(crate) fn readiness(']),('history/publish/received_placement.rs',['fn boundary_indices(', 'fn below(', 'fn external_indices(', 'fn same_hash_set(', 'pub(crate) fn check_placement('])]:
            path=self.root / 'stockfoil/src' / relative
            for anchor in anchors:
                with self.subTest(relative=relative,anchor=anchor):
                    original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                    with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                    path.write_text(original)

    def test_sparse_threshold_walk_cannot_be_assumed(self):
        path=self.root / 'stockfoil/src/history/publish/placement_walk.rs'
        for anchor in ['fn push_parents(', 'pub(crate) fn threshold_stops(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_placement_graph_and_depth_semantics_cannot_be_assumed(self):
        for relative,anchor in [('placement_refinement.rs','pub(crate) proof fn output_complete<'),('received_placement_refinement.rs','pub(crate) proof fn design_agrees('),('received_placement_refinement.rs','pub(crate) proof fn inserted_depths(')]:
            with self.subTest(relative=relative,anchor=anchor):
                path=self.root / 'verification' / relative;original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_history_storage_clock_accessors_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/history/core.rs'
        for anchor in ['fn node(', 'fn parent_nodes(', 'fn author_of(', 'fn contains(', 'fn clock_for_heads(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_native_history_dispatch_cannot_bypass_checked_readiness(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        anchor = 'pub(crate) use received_readiness::{Readiness, readiness};'
        original = path.read_text()
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub(crate) use unchecked::{Readiness, readiness};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)

    def test_fragment_geometry_bodies_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/history/publish/fragment_selection.rs'
        for anchor in ['fn copy_parents(', 'fn collect_nodes(', 'fn fragment_boundary(', 'fn fragment_members(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_fragment_model_semantics_cannot_be_assumed(self):
        path=self.root / 'verification/fragment_refinement.rs'
        for anchor in ['proof fn stop_known(', 'proof fn boundary_history_union(', 'proof fn resolved_stop_indices(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_signature_recording_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/history/publish/certificate_recording.rs'
        for anchor in ['fn bump_epoch(', 'fn record_signature(', 'fn record_signatures(', 'fn record_fragment_certificate(', 'fn record_commit_certificate(', 'fn author_signature(', 'fn inventory_contains(', 'fn certificate_for<', 'fn insert_certificate(', 'fn remove_certificate(', 'fn mark_member_in_fragment(', 'fn members_all_in_fragment(', 'fn collect_covering(', 'fn all_covered_by(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original);path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_received_recording_geometry_cannot_be_assumed(self):
        path = self.root / 'verification/received_certificate.rs'
        anchor = 'pub(crate) proof fn received_recording_ready('
        original = path.read_text()
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_local_assembly_cannot_be_bypassed_or_assumed(self):
        for file, anchor in (
            ('history/publish/assembly.rs', 'pub(crate) fn assemble('),
            ('history/publish/assembly.rs', 'pub(crate) fn complete_assembled('),
            ('history/publish/verus_proofs/assembly.rs', 'pub(super) proof fn packed_cost_bound'),
            ('history/publish/verus_proofs/assembly.rs', 'pub(crate) proof fn projected_coverage('),
            ('history/publish/verus_proofs/assembly.rs', 'pub(super) proof fn uncovered_fragment_blocker('),
            ('history/publish/draft_admission.rs', 'fn admit_draft_pass('),
            ('history/publish/draft_admission.rs', 'pub(crate) fn admit_ready_drafts('),
            ('history/core.rs', 'pub fn sign('),
            ('history/publish/draft_admission.rs', 'pub(crate) fn sign_checked('),
        ):
            path = self.root / 'stockfoil/src' / file
            original = path.read_text()
            with self.subTest(anchor=anchor):
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_receive_coordinator_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/session.rs'
        for anchor in ['fn new(', 'fn step_inner(', 'fn step(', 'fn describe(', 'fn issue(', 'fn body_request(', 'fn next(', 'fn accept(', 'fn reply(', 'fn fail(', 'fn begin_bind(', 'fn done(', 'fn verified(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_receive_headroom_and_byte_origin_cannot_be_assumed(self):
        path=self.root / 'verification/admission_session_refinement.rs'
        for anchor in ['pub(crate) proof fn finish_headroom(', 'pub(crate) proof fn appended_source(', 'pub(crate) proof fn consumed_source(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_public_receive_results_and_receipt_must_use_shared_types(self):
        for relative, anchor in [
            ('stockfoil/src/admission/mod.rs', 'pub use session::{Next, Receipt, Request};'),
            ('stockfoil/src/history/mod.rs', 'pub use crate::admission::Receipt;'),
        ]:
            with self.subTest(relative=relative):
                path = self.root / relative
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '// unchecked result types'))
                with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                    audit(self.root)
                path.write_text(original)
    def test_history_wrapper_uses_checked_routing(self):
        path = self.root / 'stockfoil/src/history/core.rs'
        original = path.read_text()
        anchor = 'op.advance(self)'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'unchecked::advance(self)'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        for rel, anchor in (
            ('stockfoil/src/admission/driver.rs', 'pub(crate) fn advance('),
            ('stockfoil/src/admission/driver.rs', 'pub(crate) fn advance_with_format('),
            ('stockfoil/src/admission/verus_proofs/driver.rs', 'pub(super) proof fn binding_still_placed('),
        ):
            path = self.root / rel
            with self.subTest(anchor=anchor):
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)
    def test_admission_body_kernel_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/body.rs'
        for anchor in ['    pub(crate) fn new(', '    pub(crate) fn decoded(', '    pub(crate) fn step(', '    fn step_inner(', '    pub(crate) fn request(', '    pub(crate) fn verified(', '    fn fail(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_native_decode_status_cannot_bypass_shared_type(self):
        path = self.root / 'stockfoil/src/admission/mod.rs'
        anchor = 'pub use body::DecodeStatus;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, '// unchecked decoder status'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_native_admission_cannot_bypass_paired_io_body_kernel(self):
        path = self.root / 'stockfoil/src/lib.rs'
        anchor = 'Admission, Counts, DecodeStatus, Next, ReceiveOptions, Reply, ReplyError, Request, Ticket,'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace('Admission,', 'UncheckedAdmission,'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_admission_io_kernel_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/io.rs'
        for anchor in ['    pub(crate) fn issue(', '    pub(crate) fn accept_ticket(', '    pub(crate) fn read(', '    pub(crate) fn open_body(', '    pub(crate) fn header_ready(', '    pub(crate) fn consume(', '    pub(crate) fn compact(', '    pub(crate) fn decoded_reply', '    pub(crate) fn body_step', '    pub(crate) fn body_request', '    pub(crate) fn fail_body(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_native_reply_types_cannot_bypass_shared_ledger(self):
        path = self.root / 'stockfoil/src/admission/mod.rs'
        anchor = 'pub use io::{Counts, Reply, ReplyError, Ticket};'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, '// unchecked receive protocol'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_owned_admission_calls_cannot_be_assumed(self):
        path = self.root / 'stockfoil/src/admission/mod.rs'
        for anchor in ('pub fn counts(', 'pub fn request(', 'pub fn reply(', 'pub fn next(', 'pub(crate) fn advance('):
            with self.subTest(anchor=anchor):
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_wire_primitive_logic_cannot_be_assumed(self):
        for rel, anchor in [
            ('stockfoil/src/wire/primitives.rs', 'pub(crate) fn read_unsigned('),
            ('stockfoil/src/wire/reader.rs', '    pub(crate) fn number('),
            ('stockfoil/src/wire/reader.rs', '    pub(crate) fn blob('),
            ('stockfoil/src/wire/primitives.rs', 'pub fn header_len('),
        ]:
            with self.subTest(rel=rel, anchor=anchor):
                path = self.root / rel
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_native_wire_prefix_cannot_bypass_shared_parser(self):
        path = self.root / 'stockfoil/src/wire/mod.rs'
        original = path.read_text()
        anchor = 'pub use primitives::{MAGIC, header_len};'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub use unchecked_parser::{MAGIC, header_len};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_admission_initialization_cannot_be_trusted(self):
        for rel, anchor in [
            ('stockfoil/src/history/core.rs', 'pub fn receive(&self, options: ReceiveOptions)'),
            ('stockfoil/src/admission/mod.rs', 'pub(crate) fn with_format('),
        ]:
            path = self.root / rel
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_ticket_allocator_logic_cannot_be_assumed(self):
        path=self.root / 'stockfoil/src/admission/ticket_allocator.rs'
        for anchor in ['    pub(crate) const fn new(', '    pub(crate) fn allocate(', 'pub(crate) fn global(', 'pub(crate) fn next_ticket(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_native_global_tickets_cannot_bypass_shared_allocator(self):
        path = self.root / 'stockfoil/src/admission/mod.rs'
        anchor = 'pub(crate) use ticket_allocator::next_ticket;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub(crate) use unchecked::next_ticket;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_changed_ticket_static_reference_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        anchor = '{ &crate::admission::ticket_allocator::TICKETS }'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, '{ panic!("wrong static") }'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)
    def test_checked_error_copy_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/error.rs';anchor='    pub(crate) fn copied('
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_stream_transcript_proofs_cannot_be_assumed(self):
        path=self.root / 'verification/verifier_stream_refinement.rs'
        for anchor in ['pub(crate) proof fn extend(', 'pub(crate) proof fn pushed_bytes(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_post_member_verifier_application_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_evidence.rs'
        for anchor in ['    pub(crate) fn new(', '    pub(crate) fn finish(', '    pub(crate) fn result<', '    pub(crate) fn selected_signatures(', 'fn complete(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_coverage_initialization_application_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/coverage_index.rs'
        for anchor in ['pub(crate) fn find_author(', 'fn collect_rows(', 'fn schedule_rows(', '    pub(crate) fn new(', '    pub(crate) fn from_members(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_native_coverage_cannot_bypass_checked_initialization(self):
        path = self.root / 'stockfoil/src/admission/verify/mod.rs'
        anchor = 'pub(crate) mod coverage_index;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub(crate) mod unchecked_coverage_index;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_changed_primitive_tuple_sort_boundary_is_rejected(self):
        path=self.root / 'stockfoil/src/trusted/stdlib.rs'
        anchor='{ values.sort_unstable(); }'
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'{ values.reverse(); }'))
        with self.assertRaisesRegex(ValueError,'Trusted source changed'):audit(self.root)

    def test_coverage_graph_proofs_cannot_be_assumed(self):
        path=self.root / 'verification/coverage_semantics.rs'
        for anchor in ['pub(crate) proof fn initialized(', 'pub(crate) proof fn expand(', 'pub(crate) proof fn visit_success(', 'pub(crate) proof fn visit_error(', 'pub(crate) proof fn advance_pass(', 'pub(crate) proof fn original_evidence(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_retained_certificate_proofs_cannot_be_assumed(self):
        path=self.root / 'verification/coverage_certificate.rs'
        for anchor in ['pub(crate) proof fn selection(', 'pub(crate) proof fn selected_bit(', 'pub(crate) proof fn inherited_representative(', 'pub(crate) proof fn old_new_pair(', 'pub(crate) proof fn visit_success(', 'pub(crate) proof fn retained_refinement(', 'pub(crate) proof fn original_minimality(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_coverage_output_application_cannot_be_trusted(self):
        for rel, anchor in [('stockfoil/src/admission/verify/coverage_index.rs', '    pub(crate) fn rows('), ('stockfoil/src/admission/verify/coverage_output.rs', 'pub(crate) fn cover('), ('stockfoil/src/admission/verify/coverage_output.rs', 'pub(crate) fn select_signatures(')]:
            path = self.root / rel
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_native_whole_coverage_cannot_bypass_shared_entry(self):
        path = self.root / 'stockfoil/src/admission/verify/mod.rs'
        anchor = 'pub(crate) mod coverage_output;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub(crate) mod unchecked_coverage_output;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_selected_signature_projection_cannot_be_assumed(self):
        path = self.root / 'stockfoil/src/admission/verify/verifier_evidence.rs'
        anchor = 'pub(crate) fn selected_signatures('
        original = path.read_text()
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_changed_usize_sort_boundary_is_rejected(self):
        path=self.root / 'stockfoil/src/trusted/stdlib.rs';anchor='{ indices.sort_unstable(); }'
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'{ indices.clear(); }'))
        with self.assertRaisesRegex(ValueError,'Trusted source changed'):audit(self.root)

    def test_coverage_coordinator_application_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/coverage_run.rs'
        for anchor in ['pub(crate) fn seed_rows(', 'pub(crate) fn visit_member(', 'pub(crate) fn advance_pass(', 'pub(crate) fn step_members(']:
            with self.subTest(anchor=anchor):
                original=path.read_text();self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)
                path.write_text(original)

    def test_coverage_mask_application_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/coverage_bits.rs'
        for anchor in ['pub(crate) fn add_signature(', 'pub(crate) fn pop(', 'pub(crate) fn spread(', 'pub(crate) fn required(']:
            with self.subTest(anchor=anchor):
                original=path.read_text(); self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'): audit(self.root)
                path.write_text(original)

    def test_native_coverage_cannot_bypass_checked_coordinator(self):
        path = self.root / 'stockfoil/src/admission/verify/mod.rs'
        anchor = 'pub(crate) mod coverage_run;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub(crate) mod unchecked_coverage_run;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_received_canonical_hashing_cannot_be_trusted(self):
        for anchor in ['pub(crate) fn hash_member_metadata(', '    pub(crate) fn update(', '    pub(crate) fn end_member(']:
            with self.subTest(anchor=anchor):
                path=self.root / 'stockfoil/src/admission/verify/received_hashing.rs'
                original=path.read_text()
                self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'): audit(self.root)
                path.write_text(original)

    def test_stream_update_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_stream.rs';anchor='    pub(crate) fn update('
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_structural_handoff_and_hash_uniqueness_cannot_be_trusted(self):
        for file, anchor in [('admission/verify/member_hashes.rs','    pub(crate) fn record_member('),
                             ('admission/verify/member_hashes.rs','    fn push_distinct('),
                             ('history/publish/received_handoff.rs','pub(crate) fn bind_payloads('),
                             ('history/publish/received_handoff.rs','pub(crate) fn publish_reconstructed_members(')]:
            with self.subTest(file=file, anchor=anchor):
                path=self.root / 'stockfoil/src' / file
                original=path.read_text()
                self.assertIn(anchor,original)
                path.write_text(original.replace(anchor,'#[verifier::external_body]\n'+anchor))
                with self.assertRaisesRegex(ValueError,'Unlisted trusted'): audit(self.root)
                path.write_text(original)

    def test_stream_end_member_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_stream.rs';anchor='    pub(crate) fn end_member('
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_bound_reply_cannot_assume_checked_copy(self):
        path = self.root / 'stockfoil/src/history/publish/received_handoff.rs'
        anchor = 'pub(crate) fn bind_payloads('
        original = path.read_text()
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_queue_uses_verified_storage_and_poll(self):
        for rel, anchor in (
            ('stockfoil/src/lib.rs', 'pub use queue::{Evicted, Queue, QueueNext};'),
            ('stockfoil/src/queue.rs', 'self.missing_keys().copied()'),
        ):
            path = self.root / rel
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, 'unchecked_queue()'))
            with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                audit(self.root)
            path.write_text(original)
        path = self.root / 'stockfoil/src/queue.rs'
        original = path.read_text()
        for anchor in ('pub(crate) fn push_staged(', 'pub(crate) fn poll_staged(', 'pub(crate) fn ready_age('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_staged_ledger_and_document_use_checked_handoffs(self):
        for relative, anchors in (
            ('stockfoil/src/ledger/mod.rs', ('self.admit_checked(op, bind)', 'crate::ledger::sign::attach_signature_staged(')),
            ('stockfoil/src/document/mod.rs', ('Self::empty_with_format(',)),
        ):
            path = self.root / relative
            original = path.read_text()
            for anchor in anchors:
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, 'unchecked_staging()'))
                with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                    audit(self.root)
                path.write_text(original)
        for file, anchors in (
            ('ledger/receive.rs', ('pub(crate) fn offer_staged(', 'pub(crate) fn finish_staged_bind(')),
            ('ledger/mod.rs', ('pub fn begin_receive_with(', 'pub(crate) fn admit_checked(', 'fn bind(&mut self, _: Option<u64>,')),
            ('document/stage.rs', ('pub(crate) fn bind_stage_payloads(', 'pub(crate) fn release_stage_reference(', 'fn bind(&mut self, token: Option<u64>,')),
        ):
            path = self.root / 'stockfoil/src' / file
            original = path.read_text()
            for anchor in anchors:
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)
    def test_document_memory_receive_uses_checked_bytes_and_staging(self):
        path = self.root / 'stockfoil/src/document/mod.rs'
        original = path.read_text()
        for anchor in ('self.receive_checked(', '.sign_drafts_checked(', '.attach_signature_checked('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, 'unchecked_receive('))
            with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                audit(self.root)
            path.write_text(original)
        for file, anchor in (
            ('document/receive.rs', 'pub(crate) fn verify_memory<D:'),
            ('document/receive.rs', 'pub(crate) fn stage_memory_offer('),
            ('document/receive.rs', 'pub(crate) fn receive_memory<D:'),
            ('ledger/mod.rs', 'pub(crate) fn begin_memory_receive('),
            ('document/mod.rs', 'pub(crate) fn receive_checked('),
            ('document/stage.rs', 'pub(crate) fn reserve('),
            ('document/stage.rs', 'fn release(&mut self, token: Option<u64>)'),
            ('ledger/staging.rs', 'pub(crate) fn release_held<B:'),
        ):
            path = self.root / 'stockfoil/src' / file
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_replica_delegates_to_checked_mutation_and_update(self):
        path = self.root / 'stockfoil/src/replica.rs'
        original = path.read_text()
        for anchor in ('self.receive_checked(', 'self.sign_drafts_checked(', 'self.change_checked('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, 'unchecked_drive('))
            with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                audit(self.root)
            path.write_text(original)
        for anchor in (
            'fn finish_mutation<C,',
            '    pub fn commit<',
            '    pub fn set_permissions(',
            '    pub fn change_draft<',
            'pub(crate) fn change_checked<',
        ):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_export_cursor_uses_the_checked_codec(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        original = path.read_text()
        anchor = 'pub use export_cursor::ExportCursor;'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub use unchecked::ExportCursor;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        path = self.root / 'stockfoil/src/history/export/export_cursor.rs'
        original = path.read_text()
        for anchor in ('pub fn to_bytes(', 'pub fn from_bytes(', 'fn read_item(', 'fn write_boundary('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_export_item_uses_checked_reconstruction(self):
        for relative, anchor in (
            ('history/mod.rs', 'pub use export_item::ExportItem;'),
            ('lib.rs', 'pub use ledger::{Bind, Draft, ExportedItem, Ledger, Received, Signed};'),
        ):
            path = self.root / 'stockfoil/src' / relative
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, 'unchecked_item();'))
            with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                audit(self.root)
            path.write_text(original)
        for file, anchors in (
            ('history/export/export_members.rs', ('fn collect_order(', 'pub(crate) fn ordered_members(')),
            ('history/export/export_item.rs', ('fn build_export_item(', 'fn evidence_rows(', 'pub(crate) fn export_item_checked(')),
            ('history/core.rs', ('pub fn export_item(',)),
        ):
            path = self.root / 'stockfoil/src' / file
            original = path.read_text()
            for anchor in anchors:
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)
    def test_finite_snapshot_theorems_cannot_be_trusted(self):
        for file, anchor in (
            ('sync_snapshot.rs', 'pub(crate) proof fn installed_snapshot_includes_graph('),
            ('sync_snapshot.rs', 'pub(crate) proof fn quiescent_batch_is_installed('),
            ('sync_snapshot.rs', 'pub(crate) fn drain_accounted_batch<B:'),
            ('delivery_accounting.rs', 'pub(crate) proof fn maintain_removed('),
            ('sync_delivery.rs', 'pub(crate) fn deliver_verified_batch<B:'),
            ('sync_delivery.rs', 'pub(crate) fn deliver_replay_delta<B:'),
        ):
            path = self.root / 'verification' / file
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)

    def test_export_receive_roundtrip_cannot_be_trusted(self):
        for file, anchor in (
            ('roundtrip_verify.rs', 'pub(crate) fn verify_body('),
            ('roundtrip_file.rs', 'pub(crate) fn verify_file('),
            ('roundtrip_file.rs', 'pub(crate) fn verify_codec_file<'),
            ('roundtrip_file.rs', 'pub(crate) fn admit_codec_file<'),
            ('roundtrip_file.rs', 'pub(crate) proof fn codec_pair_encodes_file<'),
            ('roundtrip_export.rs', 'pub(crate) proof fn export_is_verifiable('),
            ('roundtrip_export.rs', 'proof fn attested_slot('),
            ('replay_invariant.rs', 'proof fn geometry_frame('),
            ('roundtrip_placement.rs', 'proof fn cutoff_path('),
            ('export_receive_roundtrip.rs', 'pub(crate) fn export_round_trip('),
            ('export_receive_roundtrip.rs', 'pub(crate) fn admit_exported('),
            ('export_receive_roundtrip.rs', 'pub(crate) fn admit_codec_exported<'),
            ('document_export_roundtrip.rs', 'pub(crate) fn export_document_round_trip_with_codecs<'),
            ('custom_codec_roundtrip.rs', 'pub(crate) fn tagged_document_round_trip('),
        ):
            path = self.root / 'verification' / file
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)

    def test_wire_encoder_uses_checked_metadata_projection(self):
        for file, anchors in (
            ('wire/tables.rs', ('fn sorted_authors(', 'fn index_keys(')),
            ('wire/projection.rs', ('pub(crate) fn project(', 'fn parents_to_columns(')),
            ('wire/verus_proofs/projection.rs', ('pub(crate) proof fn decoded_members(', 'pub(crate) proof fn decoded_rows(')),
        ):
            path = self.root / 'stockfoil/src' / file
            original = path.read_text()
            for anchor in anchors:
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_wire_encoder_uses_checked_column_writers(self):
        for file, anchors in (
            ('wire/column_write.rs', ('pub(crate) fn write_integers(', 'pub(crate) fn write_booleans(')),
            ('wire/verus_proofs/column_model.rs', ('proof fn read_written_trace(',)),
            ('wire/primitives.rs', ('pub(crate) fn append_signed(',)),
        ):
            path = self.root / 'stockfoil/src' / file
            original = path.read_text()
            for anchor in anchors:
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_wire_encoder_uses_checked_framing(self):
        path = self.root / 'stockfoil/src/wire/mod.rs'
        original = path.read_text()
        anchor = 'header_encode::encode(meta, format.as_str().as_bytes())'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'unchecked_header()'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        path = self.root / 'stockfoil/src/wire/header_encode.rs'
        original = path.read_text()
        for anchor in ('pub(crate) fn encode(', 'fn write_prefix_fields(', 'fn write_columns(', 'fn write_evidence('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
        for rel, anchor in (
            ('stockfoil/src/wire/primitives.rs', 'pub(crate) fn append_unsigned('),
            ('stockfoil/src/wire/primitives.rs', 'pub(crate) fn append_blob('),
            ('stockfoil/src/wire/primitives.rs', 'pub(crate) fn wrap_header('),
            ('stockfoil/src/wire/verus_proofs/primitives.rs', 'pub(crate) proof fn header_before_body('),
        ):
            path = self.root / rel
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_public_codec_uses_the_checked_body(self):
        path = self.root / 'stockfoil/src/lib.rs'
        original = path.read_text()
        anchor = 'pub use codec::{\n    BlockDecoder, BlockEncoder, BufferedDecoder, BufferedEncoder, Codec, Concatenated,\n    ConcatenatedDecoder, ConcatenatedEncoder, DecodeStep, StreamDecoder, StreamEncoder,\n    decode_body, encode_body,\n};'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub use unchecked::{Codec, Concatenated};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        path = self.root / 'stockfoil/src/codec.rs'
        original = path.read_text()
        for anchor in ('pub fn encode_body<C: Codec>(', 'pub fn decode_body<C: Codec>(', 'fn step_payload(', 'fn emit_chunk('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_fragment_determinism_cannot_be_trusted(self):
        path = self.root / 'verification/fragment_equivalence.rs'
        original = path.read_text()
        for anchor in ('proof fn cut_path(', 'pub(crate) proof fn boundary_deterministic(',
                       'pub(crate) proof fn members_deterministic(',
                       'pub(crate) fn select_from_equivalent_histories('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)

    def test_export_evidence_provenance_cannot_be_trusted(self):
        for relative, anchor in (
            ('stockfoil/src/history/publish/verus_proofs/attestation.rs', 'pub(crate) proof fn export_evidence_frame('),
            ('verification/attestation_growth.rs', 'proof fn preserve_export_evidence('),
            ('stockfoil/src/history/export/verus_proofs/export_item.rs', 'pub(crate) proof fn export_item_ready_from_inventory('),
            ('stockfoil/src/history/export/verus_proofs/export_item.rs', 'pub(crate) proof fn export_plan_follows('),
        ):
            path = self.root / relative
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)

    def test_export_uses_checked_snapshot_capture(self):
        path = self.root / 'stockfoil/src/document/mod.rs'
        original = path.read_text()
        anchor = 'self.ledger.export(cursor)'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'unchecked_plan()'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        for relative, anchors in (
            ('history/export/export_plan.rs', ('pub(crate) fn capture_compact(', 'fn plan_export(', 'fn partition_cursor(', 'fn ordered_additions(')),
            ('history/export/replay_export.rs', ('pub(crate) fn full_replay_plan(', 'fn schedule_plan(')),
            ('history/export/replay_delta.rs', ('pub(crate) fn export_checked(', 'fn plan_delta(', 'fn select_added(')),
            ('history/core.rs', ('pub fn export(',)),
            ('ledger/mod.rs', ('pub fn export(',)),
        ):
            path = self.root / 'stockfoil/src' / relative
            original = path.read_text()
            for anchor in anchors:
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)
    def test_public_export_uses_checked_assembly(self):
        for relative, anchor in (
            ('stockfoil/src/ledger/mod.rs', 'self.prepare_export(plan, index)'),
            ('stockfoil/src/document/mod.rs', 'self.export_item_checked(plan, index)'),
        ):
            path = self.root / relative
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, 'unchecked_export()'))
            with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                audit(self.root)
            path.write_text(original)
        for relative, anchor in (
            ('stockfoil/src/ledger/mod.rs', 'pub(crate) fn prepare_export('),
            ('stockfoil/src/document/mod.rs', 'fn resolve_export_members('),
            ('stockfoil/src/document/mod.rs', 'pub(crate) fn export_item_checked('),
            ('verification/document_export_roundtrip.rs', 'pub(crate) fn export_document_round_trip('),
        ):
            path = self.root / relative
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)

    def test_sedimentree_uses_checked_export_metadata(self):
        for relative, anchor in (
            ('stockfoil/src/sedimentree.rs', 'project(&item.id, &item.meta, &item.members, &item.checkpoints)'),
            ('stockfoil/src/sedimentree.rs', 'CommitId::new(id_bytes(hash))'),
        ):
            path = self.root / relative
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, 'unchecked_metadata('))
            with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                audit(self.root)
            path.write_text(original)
        for relative, anchor in (
            ('stockfoil/src/history/export/export_metadata.rs', 'pub(crate) fn checkpoints('),
            ('stockfoil/src/history/export/export_metadata.rs', 'pub(crate) fn describe<'),
            ('verification/sedimentree_export.rs', 'pub(crate) fn project_attested_item<'),
        ):
            path = self.root / relative
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)

    def test_export_plan_uses_checked_acknowledgements(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        original = path.read_text()
        anchor = 'pub use export_plan::ExportPlan;'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub use unchecked::ExportPlan;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        path = self.root / 'stockfoil/src/history/export/export_plan.rs'
        original = path.read_text()
        for anchor in ('pub fn acknowledge(', 'pub fn cursor('):
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_ledger_uses_checked_admission_signing_and_drain(self):
        path = self.root / 'stockfoil/src/ledger/mod.rs'
        original = path.read_text()
        anchor = 'crate::ledger::sign::sign_drafts_staged('
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'unchecked_sign_drafts('))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        for file, anchor in (
            ('ledger/drain.rs', 'pub(crate) fn drain_staged_from<B:'),
            ('ledger/sign.rs', 'pub(crate) fn sign_drafts_staged<S:'),
            ('ledger/admit.rs', 'pub(crate) fn admit_staged<B:'),
        ):
            path = self.root / 'stockfoil/src' / file
            original = path.read_text()
            self.assertIn(anchor, original)
            path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
            with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                audit(self.root)
            path.write_text(original)
    def test_native_signer_remains_the_checked_trait(self):
        path = self.root / 'stockfoil/src/lib.rs'
        original = path.read_text()
        anchor = 'pub use signer::Signer;'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub use unchecked::Signer;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_received_member_delivery_cannot_be_trusted(self):
        path = self.root / 'stockfoil/src/history/publish/received_publication.rs'
        for anchor in ['pub(crate) fn publish_received_members(', 'fn deliver_received_member(', 'fn insert_received(']:
            with self.subTest(anchor=anchor):
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_received_publication_uses_checked_composition(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        original = path.read_text()
        anchor = 'pub(crate) use received_publish::publish_verified;'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub(crate) use unchecked::publish_verified;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
        path.write_text(original)
        path = self.root / 'stockfoil/src/history/publish/received_publish.rs'
        anchor = 'pub(crate) fn publish_verified('
        original = path.read_text()
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)
    def test_received_checks_cannot_be_trusted(self):
        for file, anchor in [
            ('meta.rs', 'pub(crate) fn check_member_parents('),
            ('meta.rs', 'pub(crate) fn resolve_parent('),
            ('history/publish/received_metadata.rs', 'pub(crate) fn check_received_members('),
            ('history/publish/received_dependencies.rs', 'pub(crate) fn collect_external('),
            ('history/publish/received_dependencies.rs', 'pub(crate) fn dependencies('),
            ('history/publish/received_dependencies.rs', 'pub(crate) fn first_unadmitted('),
        ]:
            with self.subTest(file=file, anchor=anchor):
                path = self.root / 'stockfoil/src' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_received_metadata_guard_cannot_be_bypassed(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        anchor = 'pub(crate) use received_readiness::{Readiness, readiness};'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub(crate) use unchecked_readiness::{Readiness, readiness};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_stream_metadata_query_cannot_be_trusted(self):
        path=self.root / 'stockfoil/src/admission/verify/verifier_stream.rs';anchor='    pub(crate) fn meta('
        self.assertIn(anchor,path.read_text());path.write_text(path.read_text().replace(anchor,'#[verifier::external_body]\n'+anchor))
        with self.assertRaisesRegex(ValueError,'Unlisted trusted'):audit(self.root)

    def test_public_replay_cannot_hide_unchecked_composition(self):
        for file, anchor in [
            ('replay_plan.rs', 'proof fn parent_members('),
            ('replay_plan.rs', 'pub(crate) proof fn plans_same'),
            ('replay_plan.rs', 'pub(crate) fn resumed_plan'),
            ('replay_plan.rs', 'pub(crate) fn public_partial_replay'),
            ('replay_ack.rs', 'pub(crate) fn acknowledge'),
        ]:
            with self.subTest(file=file, anchor=anchor):
                path = self.root / 'verification' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_reconstruction_equivalence_cannot_be_trusted(self):
        for file, anchor in [
            ('history_equivalence.rs', 'proof fn path('),
            ('history_equivalence.rs', 'pub(crate) proof fn authorized('),
            ('history_equivalence.rs', 'pub(crate) proof fn records_equivalent('),
            ('replay_examples.rs', 'pub(crate) fn reconstruct('),
            ('replay_examples.rs', 'pub(crate) fn persisted_partial_matches_uninterrupted('),
        ]:
            with self.subTest(file=file, anchor=anchor):
                path = self.root / 'verification' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_unchecked_public_checkpoint_codecs_are_rejected(self):
        for file, anchor in [
            ('materialize/checkpoint.rs', '    pub fn to_bytes('),
            ('materialize/checkpoint.rs', '    pub fn from_bytes('),
            ('materialize/checkpoint.rs', '    fn decode('),
            ('materialize/steps/checkpoint_parts.rs', 'pub(crate) fn decode_progress('),
            ('wire/rejection_codec.rs', 'pub(crate) fn decode('),
            ('wire/verus_proofs/rejection_codec.rs', 'pub(crate) proof fn encoding_decodes('),
        ]:
            with self.subTest(file=file, anchor=anchor):
                path = self.root / 'stockfoil/src' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_checkpoint_codec_cannot_be_shadowed_in_production(self):
        path = self.root / 'stockfoil/src/materialize/checkpoint.rs'
        path.write_text(path.read_text() + '\nimpl Checkpoint { pub fn shadow_to_bytes(&self) -> Vec<u8> { Vec::new() } }\n')
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_public_cursor_codec_is_rejected(self):
        for file, anchor in [
            ('materialize/view.rs', '    pub fn to_bytes('),
            ('materialize/view.rs', '    pub fn from_bytes('),
            ('materialize/view.rs', '    fn decode_cursor('),
            ('wire/permission_map_codec.rs', 'pub(crate) fn decode('),
            ('wire/verus_proofs/permission_map_codec.rs', 'pub(crate) proof fn encoding_decodes('),
            ('write_permissions.rs', '    pub(crate) fn ordered_keys('),
        ]:
            with self.subTest(file=file, anchor=anchor):
                path = self.root / 'stockfoil/src' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_cursor_codec_cannot_be_shadowed_in_production(self):
        path = self.root / 'stockfoil/src/materialize/view.rs'
        path.write_text(path.read_text() + '\nimpl MaterializationCursor { pub fn shadow_from_bytes(_: &[u8]) -> Self { todo!() } }\n')
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_metadata_codecs_are_rejected(self):
        for file, anchor in [
            ('wire/reader.rs', '    pub(crate) fn take('),
            ('wire/reader.rs', '    pub(crate) fn count('),
            ('wire/metadata_encoding.rs', 'pub(crate) fn encode_hashes('),
            ('wire/permission_codec.rs', 'pub(crate) fn decode_permission('),
        ]:
            with self.subTest(file=file):
                path = self.root / 'stockfoil/src' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_reader_cannot_bypass_checked_implementation(self):
        path = self.root / 'stockfoil/src/wire/mod.rs'
        anchor = 'pub(crate) mod reader;'
        self.assertIn(anchor, path.read_text())
        path.write_text(path.read_text().replace(anchor, 'pub(crate) mod unchecked_reader;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_counter_origin_and_invariants_are_rejected(self):
        for file, anchor in [
            ('materialize/feedback.rs', '    pub(crate) fn new(next: Checkpoint,'),
            ('materialize/steps/verus_proofs/invariants.rs', 'pub(crate) proof fn translated_inventory('),
            ('materialize/steps/verus_proofs/invariants.rs', 'pub(crate) proof fn round_preserves_counts('),
            ('materialize/steps/verus_proofs/invariants.rs', '    pub(crate) proof fn counter_consistency_definition()'),
        ]:
            with self.subTest(file=file, anchor=anchor):
                path = self.root / 'stockfoil/src' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_unchecked_checkpoint_invariants_are_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/verus_proofs/invariants.rs'
        original = path.read_text()
        for anchor in ['    pub(crate) proof fn checkpoint_consistency_definition()',
                       'pub(crate) proof fn rejection_count_union(',
                       'pub(crate) proof fn round_preserves_alignment(']:
            with self.subTest(anchor=anchor):
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '#[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_unchecked_source_lifecycle_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/verus_proofs/core.rs'
        original = path.read_text()
        anchor = '    pub(crate) proof fn source_consistency_definition()'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, '    #[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_unchecked_commit_metadata_is_rejected(self):
        for rel, anchor in [
            ('stockfoil/src/history/publish/publication.rs', 'pub(crate) fn prepare_metadata('),
            ('stockfoil/src/history/publish/commit_builder.rs', '    pub(crate) fn finish('),
            ('stockfoil/src/history/publish/commit_builder.rs', '    pub fn signing_bytes('),
        ]:
            with self.subTest(rel=rel, anchor=anchor):
                path = self.root / rel
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)
    def test_builder_export_wiring_is_guarded(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        original = path.read_text()
        anchor = 'pub use commit_builder::{CommitBuilder, Prepared};'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, 'pub use unchecked::{CommitBuilder, Prepared};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_edit_phases_are_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/edit.rs'
        original = path.read_text()
        for anchor in ['pub(crate) fn begin_edit<', 'pub(crate) fn finish_edit<']:
            with self.subTest(anchor=anchor):
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)

    def test_unchecked_hashing_entrypoints_are_rejected(self):
        for file, anchor in [
            ('history/core.rs', '    pub fn begin_commit('),
            ('history/publish/publication.rs', 'pub(crate) fn begin_commit_checked('),
            ('ledger/mod.rs', '    pub fn begin_commit('),
            ('history/publish/commit_builder.rs', '    pub fn update('),
            ('history/publish/commit_builder.rs', '    pub fn finish('),
            ('document/mod.rs', '    pub fn commit<'),
            ('materialize/core.rs', '    pub fn change<'),
            ('materialize/steps/change.rs', 'pub(crate) fn change_checked<'),
        ]:
            with self.subTest(file=file, anchor=anchor):
                path = self.root / 'stockfoil/src' / file
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '    #[verifier::external_body]\n' + anchor, 1))
                try:
                    with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                        audit(self.root)
                finally:
                    path.write_text(original)
    def test_changed_blake3_adapter_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/blake3_boundary.rs'
        original = path.read_text()
        self.assertIn('self.inner.update(bytes)', original)
        path.write_text(original.replace('self.inner.update(bytes)', 'self.inner.update(&[])'))
        with self.assertRaisesRegex(ValueError, 'Trusted BLAKE3 boundary changed'):
            audit(self.root)

    def test_blake3_dependencies_are_pinned(self):
        for file in BLAKE3_DEPENDENCIES:
            with self.subTest(file=file):
                path = self.root / file
                original = path.read_text()
                path.write_text(original + '\n')
                with self.assertRaisesRegex(ValueError, 'Pinned BLAKE3 dependency changed'):
                    audit(self.root)
                path.write_text(original)

    def test_unchecked_publication_bodies_are_rejected(self):
        for relative, anchor in [
            ('history/core.rs', '    pub fn publish_commit('),
            ('history/publish/publication.rs', 'pub(crate) fn publish_commit_checked('),
            ('ledger/mod.rs', '    pub fn commit('),
            ('document/mod.rs', '    pub(crate) fn publish_prepared('),
        ]:
            with self.subTest(anchor=anchor):
                path = self.root / 'stockfoil/src' / relative
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(original)
    def test_publication_wiring_is_guarded(self):
        for relative, anchor in [
            ('stockfoil/src/history/mod.rs', 'pub use commit_builder::{CommitBuilder, Prepared};'),
            ('stockfoil/src/history/mod.rs', 'pub use publication::Delivered;'),
            ('stockfoil/src/meta.rs', 'crate::history::publication::depth'),
        ]:
            with self.subTest(relative=relative):
                path = self.root / relative
                original = path.read_text()
                self.assertIn(anchor, original)
                path.write_text(original.replace(anchor, 'unchecked_publication'))
                with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
                    audit(self.root)
                path.write_text(original)
    def test_replaced_document_storage_is_rejected(self):
        path = self.root / 'stockfoil/src/lib.rs'
        source = path.read_text()
        self.assertIn('pub use document::{Document, Export};', source)
        path.write_text(source.replace('pub use document::{Document, Export};', 'pub use unchecked::{Document, Export};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_local_acknowledgement_is_rejected(self):
        for rel, anchor in [
            ('stockfoil/src/materialize/core.rs', '    pub fn mark_local('),
            ('stockfoil/src/materialize/steps/local.rs', 'pub(crate) fn mark_local_checked('),
        ]:
            with self.subTest(rel=rel):
                path = self.root / rel
                source = path.read_text()
                self.assertIn(anchor, source)
                path.write_text(source.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(source)
    def test_unchecked_commits_since_is_rejected(self):
        path = self.root / 'stockfoil/src/ledger/mod.rs'
        source = path.read_text()
        self.assertIn('    pub fn commits_since(', source)
        path.write_text(source.replace('    pub fn commits_since(', '    #[verifier::external_body]\n    pub fn commits_since('))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_unchecked_local_metadata_is_rejected(self):
        path = self.root / 'stockfoil/src/ledger/mod.rs'
        source = path.read_text()
        self.assertIn('    pub fn author_of(', source)
        path.write_text(source.replace('    pub fn author_of(', '    #[verifier::external_body]\n    pub fn author_of('))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_replaced_draft_type_is_rejected(self):
        path = self.root / 'stockfoil/src/lib.rs'
        source = path.read_text()
        self.assertIn('pub use ledger::{Bind, Draft, ExportedItem, Ledger, Received, Signed};', source)
        path.write_text(source.replace('Draft,', 'UncheckedDraft,'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_removed_local_module_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/mod.rs'
        source = path.read_text()
        self.assertIn('pub(crate) mod local;', source)
        path.write_text(source.replace('pub(crate) mod local;', ''))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_public_update_is_rejected(self):
        for rel, anchor in [
            ('stockfoil/src/materialize/core.rs', '    pub fn update<'),
            ('stockfoil/src/materialize/steps/update.rs', 'pub(crate) fn update_checked<'),
        ]:
            with self.subTest(rel=rel):
                path = self.root / rel
                source = path.read_text()
                self.assertIn(anchor, source)
                path.write_text(source.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(source)
    def test_unchecked_progress_aggregation_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/progress.rs'
        source = path.read_text()
        self.assertIn('    pub(crate) fn accumulate(', source)
        path.write_text(source.replace('    pub(crate) fn accumulate(', '    #[verifier::external_body]\n    pub(crate) fn accumulate('))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_replaced_progress_export_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/mod.rs'
        source = path.read_text()
        self.assertIn('pub use progress::Progress;', source)
        path.write_text(source.replace('pub use progress::Progress;', 'pub use unchecked::Progress;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_removed_update_module_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/mod.rs'
        source = path.read_text()
        self.assertIn('pub(crate) mod update;', source)
        path.write_text(source.replace('pub(crate) mod update;', ''))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_step_rounds_are_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/step.rs'
        source = path.read_text()
        self.assertIn('fn drive_batches<', source)
        path.write_text(source.replace('fn drive_batches<', '    #[verifier::external_body]\n    fn drive_batches<'))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_unchecked_public_step_is_rejected(self):
        for rel, anchor in [
            ('stockfoil/src/materialize/core.rs', '    pub fn step<'),
            ('stockfoil/src/materialize/steps/step.rs', 'pub(crate) fn step_checked<'),
        ]:
            with self.subTest(rel=rel):
                path = self.root / rel
                source = path.read_text()
                self.assertIn(anchor, source)
                path.write_text(source.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(source)
    def test_unchecked_application_call_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/step.rs'
        source = path.read_text()
        self.assertIn('fn apply<M:', source)
        path.write_text(source.replace('fn apply<M:', '#[verifier::external_body]\nfn apply<M:'))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_replaced_materializer_trait_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/mod.rs'
        source = path.read_text()
        self.assertIn('pub use materializer::{Materializer, Step};', source)
        path.write_text(source.replace('pub use materializer::{Materializer, Step};', 'pub use unchecked::{Materializer, Step};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_replaced_drive_error_is_rejected(self):
        path = self.root / 'stockfoil/src/lib.rs'
        source = path.read_text()
        self.assertIn('pub use drive_error::DriveError;', source)
        path.write_text(source.replace('pub use drive_error::DriveError;', 'pub use unchecked::DriveError;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_payload_mapping_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/batch.rs'
        source = path.read_text()
        self.assertIn('    pub fn map_payload<', source)
        path.write_text(source.replace('    pub fn map_payload<', '    #[verifier::external_body]\n    pub fn map_payload<'))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_unchecked_document_resolution_is_rejected(self):
        path = self.root / 'stockfoil/src/document/mod.rs'
        source = path.read_text()
        self.assertIn('    pub(crate) fn resolve_batch(', source)
        path.write_text(source.replace('    pub(crate) fn resolve_batch(', '    #[verifier::external_body]\n    pub(crate) fn resolve_batch('))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_replaced_traversal_export_is_rejected(self):
        path = self.root / 'stockfoil/src/history/walk/mod.rs'
        source = path.read_text()
        self.assertIn('pub(crate) mod traversal;', source)
        path.write_text(source.replace('pub(crate) mod traversal;', 'pub(crate) mod unchecked_traversal;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_bypassed_materialization_planner_is_rejected(self):
        path = self.root / 'stockfoil/src/history/walk/change_plan.rs'
        source = path.read_text()
        anchor = 'pub(crate) fn plan_changes_at('
        self.assertIn(anchor, source)
        path.write_text(source.replace(anchor, '#[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)
    def test_replaced_view_types_are_rejected(self):
        path = self.root / 'stockfoil/src/materialize/mod.rs'
        source = path.read_text()
        self.assertIn('pub use view::ViewPoint;', source)
        path.write_text(source.replace('pub use view::ViewPoint;', 'pub use unchecked::ViewPoint;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_bypassed_materialization_emitter_is_rejected(self):
        path = self.root / 'stockfoil/src/history/walk/change_plan.rs'
        source = path.read_text()
        anchor = 'pub(crate) fn emit_next_changes('
        self.assertIn(anchor, source)
        path.write_text(source.replace(anchor, '#[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)
    def test_unchecked_public_completion_is_rejected(self):
        for rel, anchor in [
            ('stockfoil/src/materialize/core.rs', '    pub fn complete('),
            ('stockfoil/src/materialize/steps/complete.rs', 'pub(crate) fn complete_checked('),
        ]:
            with self.subTest(rel=rel):
                path = self.root / rel
                source = path.read_text()
                self.assertIn(anchor, source)
                path.write_text(source.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(source)
    def test_replaced_immutable_batch_export_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/mod.rs'
        source = path.read_text()
        self.assertIn('pub use batch::{Batch, Event};', source)
        path.write_text(source.replace('pub use batch::{Batch, Event};', 'pub use unchecked::{Batch, Event};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_replaced_checkpoint_export_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/mod.rs'
        source = path.read_text()
        self.assertIn('pub use checkpoint::{Checkpoint, Follow};', source)
        path.write_text(source.replace('pub use checkpoint::{Checkpoint, Follow};', 'pub use unchecked::{Checkpoint, Follow};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_public_plan_is_rejected(self):
        for rel, anchor in [
            ('stockfoil/src/materialize/core.rs', '    pub fn plan('),
            ('stockfoil/src/materialize/steps/plan.rs', 'pub(crate) fn plan_checked('),
        ]:
            with self.subTest(rel=rel):
                path = self.root / rel
                source = path.read_text()
                self.assertIn(anchor, source)
                path.write_text(source.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(source)
    def test_replaced_ledger_storage_is_rejected(self):
        path = self.root / 'stockfoil/src/lib.rs'
        source = path.read_text()
        self.assertIn('pub use ledger::{Bind, Draft, ExportedItem, Ledger, Received, Signed};', source)
        path.write_text(source.replace('Ledger,', 'UncheckedLedger,'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_policy_equality_is_rejected(self):
        path = self.root / 'stockfoil/src/write_permissions.rs'
        source = path.read_text()
        self.assertIn('    fn eq(&self', source)
        path.write_text(source.replace('    fn eq(&self', '    #[verifier::external_body]\n    fn eq(&self'))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_unchecked_cascade_rejection_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/events.rs'
        source = path.read_text()
        self.assertIn('pub(crate) fn is_rejected(', source)
        path.write_text(source.replace('pub(crate) fn is_rejected(', '#[verifier::external_body]\npub(crate) fn is_rejected('))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_unchecked_completion_counter_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/complete.rs'
        source = path.read_text()
        self.assertIn('fn add_count(', source)
        path.write_text(source.replace('fn add_count(', '#[verifier::external_body]\nfn add_count('))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_replaced_application_report_types_are_rejected(self):
        path = self.root / 'stockfoil/src/materialize/mod.rs'
        source = path.read_text()
        self.assertIn('pub use feedback::{Applied, Rejection};', source)
        path.write_text(source.replace('pub use feedback::{Applied, Rejection};', 'pub use unchecked::{Applied, Rejection};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_public_current_is_rejected(self):
        for rel, anchor in [
            ('stockfoil/src/materialize/core.rs', '    pub fn is_current('),
            ('stockfoil/src/materialize/steps/plan.rs', 'pub(crate) fn is_current_checked('),
        ]:
            with self.subTest(rel=rel):
                path = self.root / rel
                source = path.read_text()
                self.assertIn(anchor, source)
                path.write_text(source.replace(anchor, '    #[verifier::external_body]\n' + anchor))
                with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
                    audit(self.root)
                path.write_text(source)
    def test_unchecked_ledger_view_is_rejected(self):
        path = self.root / 'stockfoil/src/ledger/mod.rs'
        source = path.read_text()
        self.assertIn('    pub fn view(&self', source)
        path.write_text(source.replace('    pub fn view(&self', '    #[verifier::external_body]\n    pub fn view(&self'))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_unchecked_clock_equality_is_rejected(self):
        path = self.root / 'stockfoil/src/history/graph/tree.rs'
        path.write_text(path.read_text() + '\nimpl Clock { pub fn shadow_eq(&self) -> bool { true } }\n')
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_history_binding_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/core.rs'
        original = path.read_text()
        anchor = '    pub(crate) fn check_history('
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, '    #[verifier::external_body]\n' + anchor))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_replaced_materialization_export_is_rejected(self):
        path = self.root / 'stockfoil/src/lib.rs'
        source = path.read_text()
        self.assertIn('Materialization, Materializer,', source)
        path.write_text(source.replace('Materialization, Materializer,', 'UncheckedMaterialization, Materializer,'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_replaced_completion_module_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/steps/mod.rs'
        source = path.read_text()
        self.assertIn('pub(crate) mod complete;', source)
        path.write_text(source.replace('pub(crate) mod complete;', 'pub(crate) mod unchecked_complete;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_unchecked_correction_restart_is_rejected(self):
        path = self.root / 'stockfoil/src/materialize/feedback.rs'
        source = path.read_text()
        self.assertIn('    pub(crate) fn restart_from(', source)
        path.write_text(source.replace('    pub(crate) fn restart_from(', '    #[verifier::external_body]\n    pub(crate) fn restart_from('))
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted'):
            audit(self.root)

    def test_replaced_joint_step_module_is_rejected(self):
        path = self.root / 'stockfoil/src/history/walk/mod.rs'
        source = path.read_text()
        self.assertIn('pub(crate) mod traversal_step;', source)
        path.write_text(source.replace('pub(crate) mod traversal_step;', 'pub(crate) mod unchecked_step;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_replaced_public_iterator_module_is_rejected(self):
        path = self.root / 'stockfoil/src/history/walk/mod.rs'
        source = path.read_text()
        self.assertIn('pub(crate) mod commits;', source)
        path.write_text(source.replace('pub(crate) mod commits;', 'pub(crate) mod unchecked_commits;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_changed_range_bound_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        path.write_text(path.read_text().replace('map.range(..limit)', 'map.range(..=limit)'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)

    def test_replaced_public_history_export_is_rejected(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        source = path.read_text()
        self.assertIn('pub use core::{Ancestry, History};', source)
        path.write_text(source.replace('pub use core::{Ancestry, History};', 'pub use unchecked::{Ancestry, History};'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_replaced_public_ancestry_export_is_rejected(self):
        path = self.root / 'stockfoil/src/lib.rs'
        source = path.read_text()
        self.assertIn('Ancestry, Checkpoint,', source)
        path.write_text(source.replace('Ancestry, Checkpoint,', 'UncheckedAncestry, Checkpoint,'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_replaced_traversal_constructor_module_is_rejected(self):
        path = self.root / 'stockfoil/src/history/walk/mod.rs'
        source = path.read_text()
        self.assertIn('pub(crate) mod traversal_init;', source)
        path.write_text(source.replace('pub(crate) mod traversal_init;', 'pub(crate) mod unchecked_init;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_changed_node_index_representation_is_rejected(self):
        path = self.root / 'stockfoil/src/history/graph/clock.rs'
        source = path.read_text()
        self.assertIn('pub struct NodeIdx(pub(crate) u32)', source)
        path.write_text(source.replace('pub struct NodeIdx(pub(crate) u32)', 'pub struct NodeIdx(pub(crate) u64)'))
        with self.assertRaisesRegex(ValueError, 'Trusted key dependency changed'):
            audit(self.root)
    def test_replaced_public_iterator_export_is_rejected(self):
        path = self.root / 'stockfoil/src/history/mod.rs'
        source = path.read_text()
        self.assertIn('pub use commits::Commits;', source)
        path.write_text(source.replace('pub use commits::Commits;', 'pub use unchecked::Commits;'))
        with self.assertRaisesRegex(ValueError, 'Public API wiring changed'):
            audit(self.root)
    def test_changed_commit_order_is_rejected(self):
        path = self.root / 'stockfoil/src/commit_hash.rs'
        path.write_text(path.read_text().replace('PartialOrd, Ord,', ''))
        with self.assertRaisesRegex(ValueError, 'Trusted key dependency changed'):
            audit(self.root)

    def test_changed_library_contract(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        path.write_text(path.read_text().replace('nodes.sort_unstable();', 'nodes.clear();'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)

    def test_replaced_fallible_reservation_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        path.write_text(path.read_text().replace('v.try_reserve(additional).is_ok()',
            '{ v.reserve(additional); true }'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)

    def test_exposed_once_cell_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        path.write_text(path.read_text().replace('cell: OnceLock<T>', 'pub(crate) cell: OnceLock<T>'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)

    def test_exposed_atomic_cell_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        path.write_text(path.read_text().replace('value: AtomicU64,', 'pub(crate) value: AtomicU64,'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)

    def test_replaced_static_reference_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        source = path.read_text()
        self.assertIn('&crate::history::identity::ALLOCATOR', source)
        path.write_text(source.replace('&crate::history::identity::ALLOCATOR',
            'Box::leak(Box::new(crate::history::identity::Allocator::new(1)))'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)
    def test_changed_atomic_erasure_bridge_is_rejected(self):
        path = self.root / 'stockfoil/src/trusted/stdlib.rs'
        path.write_text(path.read_text().replace('verus_exec_expr!($body)', 'verus_exec_expr!({})'))
        with self.assertRaisesRegex(ValueError, 'Trusted source changed'):
            audit(self.root)

    def test_new_assumption_in_application(self):
        path = self.root / 'stockfoil/src/history/graph/candidates.rs'
        path.write_text(path.read_text() + '\nproof fn unsound() { assume(false); }\n')
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted declaration'):
            audit(self.root)

    def test_changed_key_representation(self):
        for rel in ['stockfoil/src/author.rs', 'stockfoil/src/commit_hash.rs']:
            with self.subTest(rel=rel):
                path = self.root / rel
                original = path.read_text()
                path.write_text(original.replace('PartialEq, Eq', 'Eq'))
                with self.assertRaisesRegex(ValueError, 'Trusted key dependency changed'):
                    audit(self.root)
                path.write_text(original)
    def test_new_unchecked_application_body(self):
        path = self.root / 'stockfoil/src/history/graph/candidates.rs'
        path.write_text(path.read_text() + '\n#[verifier::external_body] fn unchecked() {}\n')
        with self.assertRaisesRegex(ValueError, 'Unlisted trusted declaration'):
            audit(self.root)

    def test_import_outside_audit(self):
        path = self.root / 'verification/main.rs'
        path.write_text(path.read_text() + '\n#[path = "../../escape.rs"] mod escape;\n')
        with self.assertRaisesRegex(ValueError, 'outside audited roots'):
            audit(self.root)

    def test_spec_coupled_to_internal_history_representation_is_rejected(self):
        for rel in ['verification/spec.rs', 'verification/api_contracts.rs']:
            path = self.root / rel
            original = path.read_text()
            for token in ['event_author', 'admitted_hashes', 'topology', 'admission_safe', 'driver_view', 'NodeIdx']:
                with self.subTest(rel=rel, token=token):
                    path.write_text(original + f'\n// coupled: {token}\n')
                    with self.assertRaisesRegex(ValueError, 'Spec coupled to internal History representation'):
                        audit(self.root)
            path.write_text(original)

    def test_standalone_spec_importing_implementation_module_is_rejected(self):
        path = self.root / 'verification/spec.rs'
        original = path.read_text()
        for imp in ['use crate::history::History;', 'use crate::{graph, author::Author};']:
            with self.subTest(imp=imp):
                path.write_text(imp + '\n' + original)
                with self.assertRaisesRegex(ValueError, 'Standalone spec imports implementation module'):
                    audit(self.root)
        path.write_text(original)

    def test_unlisted_unverified_code_outside_verus_is_rejected(self):
        path = self.root / 'stockfoil/src/history/graph/candidates.rs'
        path.write_text(path.read_text() + '\npub fn unchecked_outside_verus() {}\n')
        with self.assertRaisesRegex(ValueError, 'Unlisted unverified code outside verus!'):
            audit(self.root)

    def test_unmounted_production_module_is_rejected(self):
        path = self.root / 'stockfoil/src/sneaky.rs'
        path.write_text('pub fn unverified() {}\n')
        with self.assertRaisesRegex(ValueError, 'Production module not mounted in verification/main.rs'):
            audit(self.root)

    def test_unmounted_verus_proofs_file_is_rejected(self):
        path = self.root / 'stockfoil/src/ledger/verus_proofs/orphan.rs'
        path.write_text('pub fn orphan() {}\n')
        with self.assertRaisesRegex(ValueError, 'Production module not mounted in verification/main.rs'):
            audit(self.root)

    def test_proof_edits_inside_verus_do_not_trigger_wiring_hash(self):
        path = self.root / 'stockfoil/src/ledger/mod.rs'
        original = path.read_text()
        anchor = 'pub fn author(&self) -> (out:Author) ensures out == self.author_view(), { self.author }'
        self.assertIn(anchor, original)
        path.write_text(original.replace(anchor, '// verified comment inside verus!\n    ' + anchor))
        self.assertEqual(audit(self.root), 65)
        path.write_text(original)


if __name__ == '__main__':
    unittest.main()
