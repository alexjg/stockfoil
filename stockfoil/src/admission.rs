//! Receiving a stored item: the one operation that needs host requests.
//!
//! An [`Admission`] owns its progress and buffers and never borrows the history
//! between calls. It asks the host to read the stored item, run the application
//! decoder, and bind payload IDs, and it hashes and verifies everything itself:
//! there is no host reply that means "verified".
//!
//! An operation does not know where its item is stored. The host does: storage
//! keys are the host's business and need not be content hashes (an encrypted
//! store, for example, knows only ciphertext digests). Nothing depends on the
//! stored representation beyond the canonical payloads it decodes to.
//!
//! ```text
//! Read*        parse the header
//! Decode*      hash canonical members; check boundaries, EOF, codec completion
//!              check signatures and coverage            (all without the history)
//! NeedHistory  dependencies and fragment placement      (History::advance)
//! Bind         payload IDs for undelivered members
//! NeedHistory  atomic publication                       (History::advance)
//! ```
pub use crate::verified::admission_body::DecodeStatus;
pub use crate::verified::admission_io::{Counts, Reply, ReplyError, Ticket};
pub use crate::verified::admission_session::{Next, Request};
pub use crate::verified::admission_value::{Admission, ReceiveOptions};
impl std::fmt::Debug for Admission {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Admission")
            .field("counts", &self.counts())
            .finish_non_exhaustive()
    }
}
pub(crate) use crate::verified::ticket_allocator::next_ticket;
