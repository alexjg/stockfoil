//! Verify shared executable code and the explicitly conditional graph models.
#[path = "../stockfoil/src/author.rs"]
pub mod author;
#[path = "../stockfoil/src/commit_hash.rs"]
pub mod commit_hash;
#[path = "../stockfoil/src/write_permission.rs"]
pub mod write_permission;

// Pure core modules verified under --no-cheating (without stdlib/crypto contracts).
#[cfg(not(stockfoil_stdlib))]
#[path = "."]
pub mod history {
    #[path = "../stockfoil/src/history/graph/ancestry_walk.rs"]
    pub mod ancestry_walk;
    #[path = "../stockfoil/src/history/graph/chain_selection.rs"]
    pub mod chain_selection;
    #[path = "../stockfoil/src/history/graph/chain_tables.rs"]
    pub mod chain_tables;
    #[path = "../stockfoil/src/history/graph/clock.rs"]
    pub mod clock;
    #[path = "../stockfoil/src/history/graph/difference.rs"]
    pub mod difference;
    #[path = "../stockfoil/src/history/walk/events.rs"]
    pub mod events;
    #[path = "../stockfoil/src/history/graph/storage.rs"]
    pub mod storage;
    #[path = "../stockfoil/src/history/graph/tree.rs"]
    pub mod tree;
}

pub mod coordinates;
pub mod graph;
pub mod fragment_partition;
pub mod walk;
pub mod authorization;
pub mod authorization_tests;
pub mod visibility;
pub mod examples;
pub mod intervals;
pub mod materialization;
pub mod tree_examples;
pub mod tree_refinement;
pub mod difference_examples;
pub mod storage_refinement;
pub mod chain_selection_refinement;
pub mod ancestry_refinement;
pub mod head_refinement;
pub mod capture_refinement;
pub mod lineage;

// Full crate modules verified with the enumerated Rust/stdlib, BLAKE3, Ed25519 and Hexane contracts.
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/trusted/mod.rs"]
pub mod trusted;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/signature.rs"]
pub mod signature;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/signer.rs"]
pub mod signer;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/write_permissions.rs"]
pub mod write_permissions;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/error.rs"]
pub mod error;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/drive_error.rs"]
pub mod drive_error;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/meta.rs"]
pub mod meta;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/codec.rs"]
pub mod codec;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/queue.rs"]
pub mod queue;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/wire/mod.rs"]
pub mod wire;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/admission/mod.rs"]
pub mod admission;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/history/mod.rs"]
pub mod history;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/ledger/mod.rs"]
pub mod ledger;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/document/mod.rs"]
pub mod document;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/materialize/mod.rs"]
pub mod materialize;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/replica.rs"]
pub mod replica;

#[cfg(stockfoil_stdlib)]
pub mod admission_body_examples;
#[cfg(stockfoil_stdlib)]
pub mod admission_examples;
#[cfg(stockfoil_stdlib)]
pub mod admission_io_examples;
#[cfg(stockfoil_stdlib)]
pub mod admission_refinement;
#[cfg(stockfoil_stdlib)]
pub mod admission_session_examples;
#[cfg(stockfoil_stdlib)]
pub mod admission_session_refinement;
#[cfg(stockfoil_stdlib)]
pub mod api_contracts;
#[cfg(stockfoil_stdlib)]
pub mod attestation_growth;
#[cfg(stockfoil_stdlib)]
pub mod body_codec_examples;
#[cfg(stockfoil_stdlib)]
pub mod builder_examples;
#[cfg(stockfoil_stdlib)]
pub mod cache_examples;
#[cfg(stockfoil_stdlib)]
pub mod candidate_examples;
#[cfg(stockfoil_stdlib)]
pub mod candidate_refinement;
#[cfg(stockfoil_stdlib)]
pub mod capture_examples;
#[cfg(stockfoil_stdlib)]
pub mod certificate_recording_examples;
#[cfg(stockfoil_stdlib)]
pub mod chain_table_refinement;
#[cfg(stockfoil_stdlib)]
pub mod change_examples;
#[cfg(stockfoil_stdlib)]
pub mod change_plan_examples;
#[cfg(stockfoil_stdlib)]
pub mod checkpoint_codec_examples;
#[cfg(stockfoil_stdlib)]
pub mod checkpoint_examples;
#[cfg(stockfoil_stdlib)]
pub mod codec_examples;
#[cfg(stockfoil_stdlib)]
pub mod complete_examples;
#[cfg(stockfoil_stdlib)]
pub mod correction_examples;
#[cfg(stockfoil_stdlib)]
pub mod counter_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_certificate;
#[cfg(stockfoil_stdlib)]
pub mod coverage_certificate_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_index_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_output_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_output_refinement;
#[cfg(stockfoil_stdlib)]
pub mod coverage_refinement;
#[cfg(stockfoil_stdlib)]
pub mod coverage_run_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_semantic_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_semantics;
#[cfg(stockfoil_stdlib)]
pub mod cursor_codec_examples;
#[cfg(stockfoil_stdlib)]
pub mod custom_codec_roundtrip;
#[cfg(stockfoil_stdlib)]
pub mod delivery_accounting;
#[cfg(stockfoil_stdlib)]
pub mod document_export_roundtrip;
#[cfg(stockfoil_stdlib)]
pub mod driver_examples;
#[cfg(stockfoil_stdlib)]
pub mod edit_examples;
#[cfg(stockfoil_stdlib)]
pub mod emission_examples;
#[cfg(stockfoil_stdlib)]
pub mod event_examples;
#[cfg(stockfoil_stdlib)]
pub mod export_cursor_examples;
#[cfg(stockfoil_stdlib)]
pub mod export_item_examples;
#[cfg(stockfoil_stdlib)]
pub mod export_plan_examples;
#[cfg(stockfoil_stdlib)]
pub mod export_receive_roundtrip;
#[cfg(stockfoil_stdlib)]
pub mod feedback_examples;
#[cfg(stockfoil_stdlib)]
pub mod fragment_equivalence;
#[cfg(stockfoil_stdlib)]
pub mod fragment_refinement;
#[cfg(stockfoil_stdlib)]
pub mod fragment_selection_examples;
#[cfg(stockfoil_stdlib)]
pub mod handoff_examples;
#[cfg(stockfoil_stdlib)]
pub mod head_examples;
#[cfg(stockfoil_stdlib)]
pub mod history_equivalence;
#[cfg(stockfoil_stdlib)]
pub mod identity_examples;
#[cfg(stockfoil_stdlib)]
pub mod index_refinement;
#[cfg(stockfoil_stdlib)]
pub mod interval_cursor_examples;
#[cfg(stockfoil_stdlib)]
pub mod ledger_admit_examples;
#[cfg(stockfoil_stdlib)]
pub mod ledger_drain_examples;
#[cfg(stockfoil_stdlib)]
pub mod lifecycle_examples;
#[cfg(stockfoil_stdlib)]
pub mod local_examples;
#[cfg(stockfoil_stdlib)]
pub mod metadata_examples;
#[cfg(stockfoil_stdlib)]
pub mod owned_traversal_examples;
#[cfg(stockfoil_stdlib)]
pub mod pending_checkpoint_examples;
#[cfg(stockfoil_stdlib)]
pub mod pending_examples;
#[cfg(stockfoil_stdlib)]
pub mod permission_examples;
#[cfg(stockfoil_stdlib)]
pub mod permission_refinement;
#[cfg(stockfoil_stdlib)]
pub mod placement_refinement;
#[cfg(stockfoil_stdlib)]
pub mod plan_examples;
#[cfg(stockfoil_stdlib)]
pub mod protocol_examples;
#[cfg(stockfoil_stdlib)]
pub mod public_api_examples;
#[cfg(stockfoil_stdlib)]
pub mod public_difference_examples;
#[cfg(stockfoil_stdlib)]
pub mod publication_examples;
#[cfg(stockfoil_stdlib)]
pub mod queue_examples;
#[cfg(stockfoil_stdlib)]
pub mod received_certificate;
#[cfg(stockfoil_stdlib)]
pub mod received_examples;
#[cfg(stockfoil_stdlib)]
pub mod received_hashing_examples;
#[cfg(stockfoil_stdlib)]
pub mod received_placement_refinement;
#[cfg(stockfoil_stdlib)]
pub mod received_publication_examples;
#[cfg(stockfoil_stdlib)]
pub mod received_readiness_examples;
#[cfg(stockfoil_stdlib)]
pub mod replay_ack;
#[cfg(stockfoil_stdlib)]
pub mod replay_delta_refinement;
#[cfg(stockfoil_stdlib)]
pub mod replay_examples;
#[cfg(stockfoil_stdlib)]
pub mod replay_export_total;
#[cfg(stockfoil_stdlib)]
pub mod replay_feedback;
#[cfg(stockfoil_stdlib)]
pub mod replay_feedback_examples;
#[cfg(stockfoil_stdlib)]
pub mod replay_fresh;
#[cfg(stockfoil_stdlib)]
pub mod replay_fresh_examples;
#[cfg(stockfoil_stdlib)]
pub mod replay_invariant;
#[cfg(stockfoil_stdlib)]
pub mod replay_live;
#[cfg(stockfoil_stdlib)]
pub mod replay_plan;
#[cfg(stockfoil_stdlib)]
pub mod replay_schedule_refinement;
#[cfg(stockfoil_stdlib)]
pub mod replay_session;
#[cfg(stockfoil_stdlib)]
pub mod resolution_examples;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_export;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_file;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_placement;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_verify;
#[cfg(stockfoil_stdlib)]
pub mod scheduler_refinement;
#[cfg(stockfoil_stdlib)]
pub mod sedimentree_export;
#[cfg(stockfoil_stdlib)]
pub mod signature_examples;
#[cfg(stockfoil_stdlib)]
pub mod source_examples;
#[cfg(stockfoil_stdlib)]
pub mod spec;
#[cfg(stockfoil_stdlib)]
pub mod spec_refinement;
#[cfg(stockfoil_stdlib)]
pub mod stage_ownership;
#[cfg(stockfoil_stdlib)]
pub mod start_examples;
#[cfg(stockfoil_stdlib)]
pub mod step_examples;
#[cfg(stockfoil_stdlib)]
pub mod sync_delivery;
#[cfg(stockfoil_stdlib)]
pub mod sync_snapshot;
#[cfg(stockfoil_stdlib)]
pub mod ticket_examples;
#[cfg(stockfoil_stdlib)]
pub mod ticket_refinement;
#[cfg(stockfoil_stdlib)]
pub mod topology_examples;
#[cfg(stockfoil_stdlib)]
pub mod traversal_init_examples;
#[cfg(stockfoil_stdlib)]
pub mod traversal_step_examples;
#[cfg(stockfoil_stdlib)]
pub mod update_examples;
#[cfg(stockfoil_stdlib)]
pub mod verifier_evidence_examples;
#[cfg(stockfoil_stdlib)]
pub mod verifier_stream_examples;
#[cfg(stockfoil_stdlib)]
pub mod verifier_stream_refinement;
#[cfg(stockfoil_stdlib)]
pub mod verifier_structure_examples;
#[cfg(stockfoil_stdlib)]
pub mod verifier_structure_refinement;
#[cfg(stockfoil_stdlib)]
pub mod wire_column_examples;
#[cfg(stockfoil_stdlib)]
pub mod wire_column_write_examples;
#[cfg(stockfoil_stdlib)]
pub mod wire_header_examples;
#[cfg(stockfoil_stdlib)]
pub mod wire_header_roundtrip_examples;
#[cfg(stockfoil_stdlib)]
pub mod wire_number_examples;
#[cfg(stockfoil_stdlib)]
pub mod wire_prefix_examples;
#[cfg(stockfoil_stdlib)]
pub mod wire_prefix_refinement;
