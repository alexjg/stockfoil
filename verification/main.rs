//! Verify shared executable code and the explicitly conditional graph models.
#[path = "../stockfoil/src/verified/clock.rs"]
pub mod clock;
#[path = "../stockfoil/src/verified/events.rs"]
pub mod events;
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
#[path = "../stockfoil/src/verified/tree.rs"]
pub mod tree;
pub mod tree_examples;
pub mod tree_refinement;
#[path = "../stockfoil/src/verified/difference.rs"]
pub mod difference;
pub mod difference_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/append_plan.rs"]
pub mod append_plan;

// The original suite also runs without these modules, with --no-cheating.
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/stdlib.rs"]
pub mod stdlib;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/candidates.rs"]
pub mod candidates;
#[cfg(stockfoil_stdlib)]
pub mod candidate_refinement;
#[cfg(stockfoil_stdlib)]
pub mod candidate_examples;
#[path = "../stockfoil/src/verified/chain_tables.rs"]
pub mod chain_tables;
#[cfg(stockfoil_stdlib)]
pub mod chain_table_refinement;

#[path = "../stockfoil/src/verified/storage.rs"]
pub mod storage;
pub mod storage_refinement;

#[path = "../stockfoil/src/verified/author.rs"]
pub mod author;
#[path = "../stockfoil/src/verified/chain_selection.rs"]
pub mod chain_selection;
pub mod chain_selection_refinement;

#[path = "../stockfoil/src/verified/commit_hash.rs"]
pub mod commit_hash;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/indexes.rs"]
pub mod indexes;
#[cfg(stockfoil_stdlib)]
pub mod index_refinement;

#[path = "../stockfoil/src/verified/author_key.rs"]
pub mod author_key;

#[path = "../stockfoil/src/verified/ancestry_walk.rs"]
pub mod ancestry_walk;
pub mod ancestry_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ancestry_cache.rs"]
pub mod ancestry_cache;
#[cfg(stockfoil_stdlib)]
pub mod cache_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/topology.rs"]
pub mod topology;
#[cfg(stockfoil_stdlib)]
pub mod topology_examples;
pub mod head_refinement;
pub mod capture_refinement;
pub mod lineage;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/captured.rs"]
pub mod captured;
#[cfg(stockfoil_stdlib)]
pub mod capture_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/heads.rs"]
pub mod heads;
#[cfg(stockfoil_stdlib)]
pub mod head_examples;

#[path = "../stockfoil/src/verified/write_permission.rs"]
pub mod write_permission;
#[cfg(stockfoil_stdlib)]
pub mod permission_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/permissions.rs"]
pub mod permissions;
#[cfg(stockfoil_stdlib)]
pub mod permission_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/write_permissions.rs"]
pub mod write_permissions;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/identity.rs"]
pub mod identity;

#[cfg(stockfoil_stdlib)]
pub mod identity_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/api_error.rs"]
pub mod api_error;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/history_data.rs"]
pub mod history_data;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/history.rs"]
pub mod history;
#[cfg(stockfoil_stdlib)]
pub mod public_api_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/chain_intervals.rs"]
pub mod chain_intervals;
#[cfg(stockfoil_stdlib)]
pub mod interval_cursor_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/schedule_queues.rs"]
pub mod schedule_queues;
#[cfg(stockfoil_stdlib)]
pub mod scheduler_refinement;

#[path = "../stockfoil/src/verified/node_key.rs"]
pub mod node_key;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/pending.rs"]
pub mod pending;

#[cfg(stockfoil_stdlib)]
pub mod pending_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/traversal_step.rs"]
pub mod traversal_step;

#[cfg(stockfoil_stdlib)]
pub mod traversal_step_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/traversal_init.rs"]
pub mod traversal_init;

#[cfg(stockfoil_stdlib)]
pub mod traversal_init_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/traversal.rs"]
pub mod traversal;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/canonical_order.rs"]
pub mod canonical_order;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/commits.rs"]
pub mod commits;

#[cfg(stockfoil_stdlib)]
pub mod public_difference_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/traversal_extension.rs"]
pub mod traversal_extension;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/owned_traversal.rs"]
pub mod owned_traversal;

#[cfg(stockfoil_stdlib)]
pub mod owned_traversal_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/change_plan.rs"]
pub mod change_plan;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/view.rs"]
pub mod view;

#[cfg(stockfoil_stdlib)]
pub mod change_plan_examples;

#[cfg(stockfoil_stdlib)]
pub mod emission_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/batch_protocol.rs"]
pub mod batch_protocol;

#[cfg(stockfoil_stdlib)]
pub mod protocol_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/checkpoint.rs"]
pub mod checkpoint;

#[cfg(stockfoil_stdlib)]
pub mod checkpoint_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_source.rs"]
pub mod materialization_source;

#[cfg(stockfoil_stdlib)]
pub mod source_examples;

#[cfg(stockfoil_stdlib)]
pub mod history_equivalence;

#[cfg(stockfoil_stdlib)]
pub mod replay_examples;

#[cfg(stockfoil_stdlib)]
pub mod replay_plan;

#[cfg(stockfoil_stdlib)]
pub mod replay_ack;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_events.rs"]
pub mod materialization_events;

#[cfg(stockfoil_stdlib)]
pub mod event_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_feedback.rs"]
pub mod materialization_feedback;

#[cfg(stockfoil_stdlib)]
pub mod feedback_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_corrections.rs"]
pub mod materialization_corrections;

#[cfg(stockfoil_stdlib)]
pub mod correction_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_driver.rs"]
pub mod materialization_driver;

#[cfg(stockfoil_stdlib)]
pub mod driver_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/clock_equality.rs"]
pub mod clock_equality;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_start.rs"]
pub mod materialization_start;

#[cfg(stockfoil_stdlib)]
pub mod start_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger.rs"]
pub mod ledger;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_plan.rs"]
pub mod materialization_plan;

#[cfg(stockfoil_stdlib)]
pub mod plan_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_complete.rs"]
pub mod materialization_complete;

#[cfg(stockfoil_stdlib)]
pub mod complete_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/document.rs"]
pub mod document;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/document_export.rs"]
pub mod document_export;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/payload_resolution.rs"]
pub mod payload_resolution;

#[cfg(stockfoil_stdlib)]
pub mod resolution_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/drive_error.rs"]
pub mod drive_error;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materializer.rs"]
pub mod materializer;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_step.rs"]
pub mod materialization_step;

#[cfg(stockfoil_stdlib)]
pub mod step_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/progress.rs"]
pub mod progress;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_update.rs"]
pub mod materialization_update;

#[cfg(stockfoil_stdlib)]
mod update_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/draft.rs"]
pub mod draft;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/local_queries.rs"]
pub mod local_queries;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_local.rs"]
pub mod materialization_local;
#[cfg(stockfoil_stdlib)]
mod local_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/publication.rs"]
pub mod publication;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/document_publication.rs"]
pub mod document_publication;

#[cfg(stockfoil_stdlib)]
mod publication_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_edit.rs"]
pub mod materialization_edit;

#[cfg(stockfoil_stdlib)]
mod edit_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/commit_metadata.rs"]
pub mod commit_metadata;

#[cfg(stockfoil_stdlib)]
mod metadata_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/blake3_boundary.rs"]
pub mod blake3_boundary;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/commit_encoding.rs"]
pub mod commit_encoding;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/commit_builder.rs"]
pub mod commit_builder;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/document_commit.rs"]
pub mod document_commit;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_change.rs"]
pub mod materialization_change;

#[cfg(stockfoil_stdlib)]
mod builder_examples;

#[cfg(stockfoil_stdlib)]
mod change_examples;

#[cfg(stockfoil_stdlib)]
mod lifecycle_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/materialization_invariants.rs"]
pub mod materialization_invariants;

#[cfg(stockfoil_stdlib)]
mod pending_checkpoint_examples;

#[cfg(stockfoil_stdlib)]
mod counter_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/reader.rs"]
pub mod reader;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/export_cursor.rs"]
pub mod export_cursor;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/codec.rs"]
pub mod codec;
#[cfg(stockfoil_stdlib)]
pub mod body_codec_examples;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_verify;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_file;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_export;
#[cfg(stockfoil_stdlib)]
pub mod roundtrip_placement;
#[cfg(stockfoil_stdlib)]
pub mod export_receive_roundtrip;
#[cfg(stockfoil_stdlib)]
pub mod document_export_roundtrip;
#[cfg(stockfoil_stdlib)]
pub mod spec;
#[cfg(stockfoil_stdlib)]
pub mod spec_refinement;
#[cfg(stockfoil_stdlib)]
pub mod api_contracts;
#[cfg(stockfoil_stdlib)]
pub mod custom_codec_roundtrip;
#[cfg(stockfoil_stdlib)]
pub mod sync_snapshot;
#[cfg(stockfoil_stdlib)]
pub mod sync_delivery;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/replay_schedule.rs"]
pub mod replay_schedule;
#[cfg(stockfoil_stdlib)]
pub mod replay_schedule_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/replay_export.rs"]
pub mod replay_export;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/replay_delta.rs"]
pub mod replay_delta;
#[cfg(stockfoil_stdlib)]
pub mod replay_delta_refinement;
#[cfg(stockfoil_stdlib)]
pub mod replay_invariant;
#[cfg(stockfoil_stdlib)]
pub mod replay_export_total;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/export_capture.rs"]
pub mod export_capture;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/export_members.rs"]
pub mod export_members;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/export_item.rs"]
pub mod export_item;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/export_metadata.rs"]
pub mod export_metadata;
#[cfg(stockfoil_stdlib)]
pub mod sedimentree_export;
#[cfg(stockfoil_stdlib)]
pub mod export_item_examples;
#[cfg(stockfoil_stdlib)]
pub mod export_cursor_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/export_plan.rs"]
pub mod export_plan;
#[cfg(stockfoil_stdlib)]
pub mod export_plan_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/metadata_encoding.rs"]
pub mod metadata_encoding;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/permission_codec.rs"]
pub mod permission_codec;

#[cfg(stockfoil_stdlib)]
pub mod codec_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/permission_map_codec.rs"]
pub mod permission_map_codec;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/view_codec.rs"]
pub mod view_codec;

#[cfg(stockfoil_stdlib)]
pub mod cursor_codec_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/rejection_codec.rs"]
pub mod rejection_codec;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/checkpoint_parts.rs"]
pub mod checkpoint_parts;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/checkpoint_codec.rs"]
pub mod checkpoint_codec;

#[cfg(stockfoil_stdlib)]
pub mod checkpoint_codec_examples;

#[cfg(stockfoil_stdlib)]
pub mod replay_feedback;

#[cfg(stockfoil_stdlib)]
pub mod replay_feedback_examples;

#[cfg(stockfoil_stdlib)]
pub mod replay_live;

#[cfg(stockfoil_stdlib)]
pub mod replay_session;

#[cfg(stockfoil_stdlib)]
pub mod replay_fresh;

#[cfg(stockfoil_stdlib)]
pub mod replay_fresh_examples;

#[cfg(stockfoil_stdlib)]
pub mod admission_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/admission_state.rs"]
pub mod admission_state;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/attestation.rs"]
pub mod attestation;
#[cfg(stockfoil_stdlib)]
pub mod attestation_growth;
#[cfg(stockfoil_stdlib)]
pub mod admission_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/member_shape.rs"]
pub mod member_shape;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_metadata.rs"]
pub mod received_metadata;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_dependencies.rs"]
pub mod received_dependencies;
#[cfg(stockfoil_stdlib)]
pub mod received_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_publication.rs"]
pub mod received_publication;
#[cfg(stockfoil_stdlib)]
pub mod received_certificate;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_publish.rs"]
pub mod received_publish;
#[cfg(stockfoil_stdlib)]
pub mod received_publication_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/member_hashes.rs"]
pub mod member_hashes;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_handoff.rs"]
pub mod received_handoff;
#[cfg(stockfoil_stdlib)]
pub mod handoff_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_hashing.rs"]
pub mod received_hashing;
#[cfg(stockfoil_stdlib)]
pub mod received_hashing_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ed25519_boundary.rs"]
pub mod ed25519_boundary;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/signature_check.rs"]
pub mod signature_check;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/signature_rows.rs"]
pub mod signature_rows;
#[cfg(stockfoil_stdlib)]
pub mod signature_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/coverage_bits.rs"]
pub mod coverage_bits;
#[cfg(stockfoil_stdlib)]
pub mod coverage_refinement;
#[cfg(stockfoil_stdlib)]
pub mod coverage_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/coverage_index.rs"]
pub mod coverage_index;
#[cfg(stockfoil_stdlib)]
pub mod coverage_index_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/coverage_run.rs"]
pub mod coverage_run;
#[cfg(stockfoil_stdlib)]
pub mod coverage_run_examples;

#[cfg(stockfoil_stdlib)]
pub mod coverage_semantics;
#[cfg(stockfoil_stdlib)]
pub mod coverage_semantic_examples;
#[cfg(stockfoil_stdlib)]
pub mod coverage_certificate;
#[cfg(stockfoil_stdlib)]
pub mod coverage_certificate_examples;

#[cfg(stockfoil_stdlib)]
pub mod coverage_output_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/coverage_output.rs"]
pub mod coverage_output;
#[cfg(stockfoil_stdlib)]
pub mod coverage_output_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/bundle_meta.rs"]
pub mod bundle_meta;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/verifier_evidence.rs"]
pub mod verifier_evidence;
#[cfg(stockfoil_stdlib)]
pub mod verifier_evidence_examples;
#[cfg(stockfoil_stdlib)]
pub mod verifier_structure_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/verifier_structure.rs"]
pub mod verifier_structure;
#[cfg(stockfoil_stdlib)]
pub mod verifier_structure_examples;
#[cfg(stockfoil_stdlib)]
pub mod verifier_stream_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/verifier_stream.rs"]
pub mod verifier_stream;
#[cfg(stockfoil_stdlib)]
pub mod verifier_stream_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/admission_body.rs"]
pub mod admission_body;

#[cfg(stockfoil_stdlib)]
pub mod admission_body_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/admission_io.rs"]
pub mod admission_io;
#[cfg(stockfoil_stdlib)]
pub mod admission_io_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ticket_allocator.rs"]
pub mod ticket_allocator;

#[cfg(stockfoil_stdlib)]
pub mod ticket_refinement;
#[cfg(stockfoil_stdlib)]
pub mod ticket_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_primitives.rs"]
pub mod wire_primitives;
#[cfg(stockfoil_stdlib)]
pub mod wire_number_examples;

#[cfg(stockfoil_stdlib)]
pub mod wire_prefix_refinement;

#[cfg(stockfoil_stdlib)]
pub mod wire_prefix_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/hexane_model.rs"]
pub mod hexane_model;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/hexane_boundary.rs"]
pub mod hexane_boundary;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_columns.rs"]
pub mod wire_columns;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_column_write.rs"]
pub mod wire_column_write;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_tables.rs"]
pub mod wire_tables;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_projection.rs"]
pub mod wire_projection;
#[cfg(stockfoil_stdlib)]
pub mod wire_column_write_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_column_model.rs"]
pub mod wire_column_model;

#[cfg(stockfoil_stdlib)]
pub mod wire_column_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_header_model.rs"]
pub mod wire_header_model;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_header_encode.rs"]
pub mod wire_header_encode;
#[cfg(stockfoil_stdlib)]
pub mod wire_header_roundtrip_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/wire_header.rs"]
pub mod wire_header;

#[cfg(stockfoil_stdlib)]
pub mod wire_header_examples;

#[cfg(stockfoil_stdlib)]
pub mod admission_session_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/admission_session.rs"]
pub mod admission_session;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/admission_driver.rs"]
pub mod admission_driver;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/format_id.rs"]
pub mod format_id;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/admission_value.rs"]
pub mod admission_value;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/queue.rs"]
pub mod queue;
#[cfg(stockfoil_stdlib)]
pub mod queue_examples;
#[cfg(stockfoil_stdlib)]
pub mod stage_ownership;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger_receive.rs"]
pub mod ledger_receive;
#[cfg(stockfoil_stdlib)]
pub mod delivery_accounting;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger_drain.rs"]
pub mod ledger_drain;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger_staging.rs"]
pub mod ledger_staging;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger_admit.rs"]
pub mod ledger_admit;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger_ingress.rs"]
pub mod ledger_ingress;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger_export.rs"]
pub mod ledger_export;
#[cfg(stockfoil_stdlib)]
pub mod ledger_admit_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/ledger_sign.rs"]
pub mod ledger_sign;
#[cfg(stockfoil_stdlib)]
pub mod ledger_drain_examples;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/document_stage.rs"]
pub mod document_stage;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/document_receive.rs"]
pub mod document_receive;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/document_ingress.rs"]
pub mod document_ingress;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/replica_drive.rs"]
pub mod replica_drive;

#[cfg(stockfoil_stdlib)]
pub mod admission_session_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/assembly.rs"]
pub mod assembly;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/draft_admission.rs"]
pub mod draft_admission;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/history_access.rs"]
pub mod history_access;

#[cfg(stockfoil_stdlib)]
pub mod placement_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/placement_walk.rs"]
pub mod placement_walk;

#[cfg(stockfoil_stdlib)]
pub mod received_placement_refinement;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_placement.rs"]
pub mod received_placement;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/received_readiness.rs"]
pub mod received_readiness;

#[cfg(stockfoil_stdlib)]
pub mod received_readiness_examples;

#[cfg(stockfoil_stdlib)]
pub mod fragment_refinement;
#[cfg(stockfoil_stdlib)]
pub mod fragment_equivalence;
#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/fragment_selection.rs"]
pub mod fragment_selection;

#[cfg(stockfoil_stdlib)]
pub mod fragment_selection_examples;

#[cfg(stockfoil_stdlib)]
#[path = "../stockfoil/src/verified/certificate_recording.rs"]
pub mod certificate_recording;

#[cfg(stockfoil_stdlib)]
pub mod certificate_recording_examples;
