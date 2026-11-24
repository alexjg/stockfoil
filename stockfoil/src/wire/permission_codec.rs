//! Production permission tags and checkpoint booleans, with exact parsing contracts.
use crate::{
    error::Error, wire::metadata_encoding::encode_hashes, wire::reader::Reader,
    write_permission::WritePermission,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    wire::metadata_encoding::encoded_hashes,
    wire::reader::{fits_count, prefix_count},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/permission_codec.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    parsed_bytes, parsed_permission, permission_bytes, permission_bytes_injective,
    permission_layout, permission_length, permission_shape, valid_permission,
};

verus! {

broadcast use vstd::seq::group_seq_lemmas;

pub(crate) fn encode_permission(out: &mut Vec<u8>, permission: &WritePermission)
    ensures final(out)@ == old(out)@ + permission_bytes(permission),
{
    match permission {
        WritePermission::Unbounded => out.push(0),
        WritePermission::Denied => out.push(1),
        WritePermission::Bounded(frontier) => { out.push(2); encode_hashes(out, frontier); },
    }
}

pub(crate) fn decode_permission(r: &mut Reader<'_>) -> (out: Result<WritePermission, Error>)
    ensures match out {
        Ok(permission) => parsed_permission(&permission, old(r).unread())
            && final(r).unread() == old(r).unread().skip(permission_length(old(r).unread())),
        Err(e) => e is Malformed && !valid_permission(old(r).unread()),
    },
{
    let ghost original = r.unread();
    Ok(match r.take(1)?[0] {
        0 => WritePermission::Unbounded,
        1 => WritePermission::Denied,
        2 => {
            let heads = r.hashes()?;
            proof {
                assert forall|i: int| 0 <= i < heads.len() implies heads@[i].0@ == original.subrange(9+32*i,9+32*(i+1)) by {
                    assert(heads@[i].0@ == original.skip(1).subrange(8+32*i,8+32*(i+1)));
                }
            }
            WritePermission::Bounded(heads)
        },
        _ => return Err(Error::Malformed("view permission")),
    })
}

pub(crate) fn read_bool(r: &mut Reader<'_>) -> (out: Result<bool, Error>)
    ensures final(r).unread() == if old(r).unread().len() == 0 { old(r).unread() } else { old(r).unread().skip(1) },
        match out {
            Ok(value) => old(r).unread().len() > 0 && old(r).unread()[0] == (if value { 1u8 } else { 0u8 }),
            Err(e) => e is Malformed && (old(r).unread().len() == 0 || old(r).unread()[0] > 1),
        },
{
    match r.take(1)?[0] {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(Error::Malformed("checkpoint boolean")),
    }
}

} // verus!
