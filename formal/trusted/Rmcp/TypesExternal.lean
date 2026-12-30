/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas

/-!
External types of the `rmcp` translation (`Rmcp.Types` imports this module).

Started at plan step S04a from the template that Aeneas generated
(`formal/translation/Rmcp/TypesExternal_Template.lean`) for the translation of commit
`f8fb6a7` with the Charon settings of S04a part 2 (derived `Debug` impls excluded), Aeneas
`nightly-2026.08.20-5d08da4`. Since the D2 fallback (2026-11-23) the translated source is the
patched copy (patch 01 on origin/main 7caec76), which gives the same translation; the `Source:`
line numbers below refer to it. Plan steps S08–S09 replaced every placeholder of that (Phase 1)
template: each type is now a `structure` that models the fields of the Rust type; the one field
that no translated code and no model looks inside (`serde_json`'s boxed `ErrorImpl`) has an
abstract type (since translation patch 03 over the `opaque` carrier
`ExtModel.SerdeJsonErrorImplCarrier : NonemptyType`, so that the opaque outcome of
`serde_json::from_slice` can contain an error). Translation patch 03 also added the entry types
`OccupiedEntry` and `VacantEntry` of `HashMap::entry` (last section). The six external types that the Phase 2 translation (plan step S21) added were
temporary placeholders over `opaque` carrier types; plan steps S26/S27 replaced them (last
section, plan Section 18): `MaybeUninit` is an inductive type of its two union fields,
`Ipv4Addr` a structure of its four octets, `Ipv6Addr` a structure of its eight segments (a
stated change of representation), `ParseIntError` a structure of its error kind, and `Arc` a
structure holding its value; `serde_json::Value`, whose values the translated code then only
moved, was a definition over an `opaque` carrier until translation patch 09 (below). Translation
patch 04
(targets K01–K20 of `skill.rs`) added four structures: `array::IntoIter`,
`str::Bytes`, `HashSet` and `serde_json::Map`. Translation patch 05 (targets N01, N03–N11 of
`metadata_resolver.rs`) added two structures, `SocketAddrV4` and `SocketAddrV6`, and two
abstract types over `opaque` carriers, `url::Url` (`ExtModel.UrlCarrier`) and the `rmcp`
newtype `Lookup` (`ExtModel.LookupCarrier`). Translation patch 08 (targets X01–X75 of
`elicitation_schema.rs`, human decision XD1) added the structure `BTreeMap` (its entries in key
order), and human decision XD3 the root types `F64` and `F32`, abstract over the `opaque`
carriers `ExtModel.F64Carrier` and `ExtModel.F32Carrier`. Translation patch 09 (targets
Y01–Y27 of `meta.rs`, human decision YD1) replaced the abstract `serde_json::Value` by an
inductive mirror of the Rust enum and added the inductive `serde_json::Number`. Translation
patch 10 (targets Q01–Q16 of `task.rs`, human decision QD1) added the `rmcp` enum `InputRequest`
as an abstract type over the `opaque` carrier `ExtModel.InputRequestCarrier`. Translation patch
21 (targets MH01–MH39 of the second half of `model.rs`, human decision MHD2) added the `rmcp`
type `Extensions` as an abstract type over the `opaque` carrier `ExtModel.ExtensionsCarrier`.
The targets AN01–AN05 of `annotated.rs` (no patch, human decision AND5) added six `chrono`
types without a carrier: the structures `Utc`, `FixedOffset`, `NaiveDate`, `NaiveDateTime`,
`DateTime` and the inductive `LocalResult`. Translation patch 23 (targets TR01–TR44 of
`transport/`, human decisions of 2026-12-08) added the `bytes`, `http` and `http-body-util` types
of the last section, `Uri`, `BoxBody` and the `AnyMap` of `http::Extensions` abstract over the
`opaque` carriers `ExtModel.UriCarrier`, `BoxBodyCarrier` and `HttpAnyMapCarrier` (`Authority` was
a fourth until human decision HVD3 of 2026-12-17 made it an exact structure). Translation patch 25
(targets TRR01–TRR17 of `handler/server/router/tool.rs`, human decisions TRRD1–TRRD8, signed off on
2026-12-14, TRRD9) added the `rmcp` type `ToolRoute` as an abstract type over the `opaque` carrier
`ExtModel.ToolRouteCarrier`, the structure `prim::Notifier` (a ghost call counter) and the structure
`IntoValues` of `HashMap::into_values` (last section). Translation patch 26 (targets PRR01–PRR12 of
`handler/server/router/prompt.rs`, human decisions PRRD1–PRRD3 of 2026-12-15, signed off on
2026-12-16, PRRD4, PRRD5) added the `rmcp` type `PromptRoute` as an abstract type over the `opaque`
carrier `ExtModel.PromptRouteCarrier` (section "Types of the `PromptRouter` registration API").
Translation patch 27 (targets HV01–HV11 of `transport/streamable_http_server/tower.rs`, human
decision HVD2 of 2026-12-17, signed off by HVD6) added the `tokio-util` type `CancellationToken`
and the newtype `prim::SharedSessionStore` as abstract types over the `opaque` carriers
`ExtModel.CancellationTokenCarrier` and `ExtModel.SharedSessionStoreCarrier` (last section). This
module declares no axiom.

The `@[rust_type]` names and the source lines in the docstrings are those Aeneas generated.
Source paths: `/rustc/library/…` is the `rust-src` of the pinned toolchain `nightly-2026-11-25`
(unchanged by the Aeneas upgrades to `nightly-2026.12.24-e70d34e`, 2026-12-29, and to
`nightly-2026.12.08-0a8562f`, 2026-12-11, which keep that nightly; record in
`formal/trusted/evidence/README.md`; Aeneas upgrade to `nightly-2026.11.28-b434e6e`, 2026-11-29,
human decision AU2: every cited `rust-src` range was compared with `nightly-2026-09-17` and
renumbered; no change of behaviour: `Arc` moved to `alloc/src/rcs/arc.rs` and got a variance
attribute, the allocator parameters of `Arc`, `HashMap`, its entries, `HashSet` and `BTreeMap`
changed their `unstable` attribute, and a comment of `IntErrorKind` was removed; record in
`formal/trusted/evidence/README.md`. Until then `nightly-2026-09-17`; Aeneas upgrade, 2026-11-24:
every cited range was compared with `nightly-2026-06-01` and renumbered; no change of behaviour,
only comments of `ArcInner` and the renaming of `i64::from_ascii_radix` to
`from_ascii_bytes_radix_impl`); `/cargo/registry/…` is the crate at the version in the path. The
justification of each model is also recorded in `formal/trusted/evidence/README.md`.
-/
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-- [core::time::Duration]
    Source: '/rustc/library/core/src/time.rs', lines 83:0-83:19

**Model: the two fields of the Rust struct** `pub struct Duration { secs: u64, nanos:
Nanoseconds }` (`time.rs` lines 83–86), with its documented invariant `nanos < 10^9` ("Always
0 <= nanos < NANOS_PER_SEC"; `Nanoseconds` is a `u32` restricted to that range). Used by
`SealOptions::ttl : Option<Duration>`; since translation patch 03 the private `seal_at` reads one
through the model of `Duration::as_millis` (`Rmcp.FunsExternal`), the only external model that
reads its fields. -/
@[rust_type "core::time::Duration"]
structure core.time.Duration : Type where
  /-- Whole seconds. -/
  secs : Std.U64
  /-- Sub-second nanoseconds. -/
  nanos : Std.U32
  /-- `nanos < NANOS_PER_SEC`. -/
  nanos_lt : nanos.val < 1000000000

/-- [std::collections::hash::map::HashMap]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 245:0-250:1

**Model: association list.** `entries` lists the key-value pairs of the map; `hash_builder`
is the `S` value the Rust map stores and `alloc` the allocator of its table (std wraps
`hashbrown::HashMap { hash_builder: S, table: RawTable<(K, V), A> }`, hashbrown 0.17.1 as
pinned by the toolchain's `library/Cargo.lock`, `src/map.rs`). The order of `entries` carries
no meaning: the translated code only calls `get`, `clone`, `contains_key`, `is_empty`, `entry`
(with `VacantEntry::insert`), `insert` (since the transport cycle: TR43 `negotiate_version_headers`
inserts the `mcp-protocol-version` header into the map it is given), `HashMap::new` and, since
translation patch 25, `remove` and `into_values` with `IntoValues::next`; none of these reveals the
table order except `IntoValues::next`, which yields the values in the table order (in the model,
the order of `entries`; `TRUSTED_BASE.md`, bullet "`ToolRouter` registration and visibility",
item (4)), the opaque `prim::visible_tools` of patch 25, whose model lists the visible tools in
the order of `entries` where Rust's `values()` follows the table (`list_all` sorts them), and
`prim::all_prompts` of patch 26, whose model lists the `attr` of every route in the order of
`entries` where Rust's `values()` follows the table (`PromptRouter`'s `list_all` sorts them; the
relative order of prompts of equal names, `PromptRouter` observation O3, stays the table's).

The Rust invariant "no two keys are equal" is not part of the type: a generic `clone` could not
preserve a proof of it (`K::clone` is an arbitrary function). Since translation patch 03 one
translated function builds a map, `new_with_keyring` (through `HashMap::new`, `entry` and
`VacantEntry::insert`), and since the transport cycle TR43 updates one (through `insert`, whose
model replaces the value of the first entry with an equal key, or appends the pair if there is
none); all these models add an entry only for a key that no entry has. A statement that needs the
invariant takes it as a hypothesis (the codec-state invariant, plan Section 4) or proves it for
the maps that `new_with_keyring` builds and that `insert` updates.
`std.collections.hash.map.HashMap.get` returns the value of the first entry whose key equals
the query, which is the Rust result whenever the keys are pairwise distinct. -/
@[rust_type "std::collections::hash::map::HashMap"]
structure std.collections.hash.map.HashMap (K : Type) (V : Type) (S : Type) (A : Type) :
    Type where
  /-- The `BuildHasher` value of the map (`hash_builder` in hashbrown). -/
  hash_builder : S
  /-- The allocator of the table. -/
  alloc : A
  /-- The key-value pairs. -/
  entries : List (K × V)

/-- [std::hash::random::RandomState]
    Source: '/rustc/library/std/src/hash/random.rs', lines 35:0-35:22

**Model: the two fields of the Rust struct** `pub struct RandomState { k0: u64, k1: u64 }`
(`random.rs` lines 35–38), the SipHash keys. -/
@[rust_type "std::hash::random::RandomState"]
structure std.hash.random.RandomState : Type where
  /-- First SipHash key. -/
  k0 : Std.U64
  /-- Second SipHash key. -/
  k1 : Std.U64

/-- [std::hash::random::DefaultHasher]
    Source: '/rustc/library/std/src/hash/random.rs', lines 94:0-94:24

**Model: the keys and the bytes written so far.** The Rust value is
`DefaultHasher(SipHasher13)` (`random.rs` line 94). `SipHasher13` treats successive `write`
calls as one byte stream, and `finish` depends only on the keys and that stream
(`core/src/hash/sip.rs`, `impl Hasher for Hasher<S>`). The state is therefore modelled as the
keys and the concatenation of the written bytes; `finish` applies the opaque function
`ExtModel.sipHash13` (`Rmcp.FunsExternal`). -/
@[rust_type "std::hash::random::DefaultHasher"]
structure std.hash.random.DefaultHasher : Type where
  /-- First SipHash key. -/
  k0 : Std.U64
  /-- Second SipHash key. -/
  k1 : Std.U64
  /-- All bytes written so far, in order. -/
  written : List Std.U8

/-- [alloc::string::FromUtf8Error]
    Source: '/rustc/library/alloc/src/string.rs', lines 395:0-395:24

**Model: the `bytes` field.** The Rust struct is `FromUtf8Error { bytes: Vec<u8>, error:
Utf8Error }` (`string.rs` lines 395–398). The `error` field (the position of the first invalid
sequence) is not modelled: no translated code reads it (its only use, in `open_rs2_at`, maps
the error to `RequestStateError::InvalidKeyId` without inspecting it). -/
@[rust_type "alloc::string::FromUtf8Error"]
structure alloc.string.FromUtf8Error : Type where
  /-- The bytes that `String::from_utf8` rejected. -/
  bytes : alloc.vec.Vec Std.U8

/-- The carrier of `ExtModel.SerdeJsonErrorImpl`: an opaque type together with the fact that it
has an element (`NonemptyType`; a Rust `ErrorImpl` exists). Opaque, adds no axiom. -/
opaque ExtModel.SerdeJsonErrorImplCarrier : NonemptyType

/-- The content of a `serde_json` error (`serde_json-1.0.157/src/error.rs`, `struct ErrorImpl`
behind the `Box`). **Abstract**: no translated function and no external model inspects one;
only the opaque outcome `ExtModel.serdeJsonFromSlice` of the `serde_json::from_slice` model
(`Rmcp.FunsExternal`) may contain one, which is why the type is known to be nonempty. -/
def ExtModel.SerdeJsonErrorImpl : Type := ExtModel.SerdeJsonErrorImplCarrier.type

/-- A `serde_json` error content exists (the carrier's property). -/
instance ExtModel.SerdeJsonErrorImpl.nonempty : Nonempty ExtModel.SerdeJsonErrorImpl :=
  ExtModel.SerdeJsonErrorImplCarrier.property

/-- [serde_json::error::Error]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/error.rs', lines 17:0-17:16

**Model: the one field of the Rust struct** `pub struct Error { err: Box<ErrorImpl> }`
(`error.rs` lines 17–22), with the boxed content opaque (`ExtModel.SerdeJsonErrorImpl`). It
occurs only as the payload of `RequestStateError::{Serialization, Deserialization}`. -/
@[rust_type "serde_json::error::Error"]
structure serde_json.error.Error : Type where
  /-- The boxed error content. -/
  err : ExtModel.SerdeJsonErrorImpl

/-- A `serde_json` error exists (from `ExtModel.SerdeJsonErrorImpl.nonempty`). -/
instance serde_json.error.Error.nonempty : Nonempty serde_json.error.Error :=
  let ⟨e⟩ := ExtModel.SerdeJsonErrorImpl.nonempty; ⟨{ err := e }⟩

/-- [zeroize::Zeroizing]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/zeroize-1.9.2/src/lib.rs', lines 584:0-584:41

**Model: a wrapper around the value.** The Rust type is the `repr(transparent)` tuple struct
`pub struct Zeroizing<Z: Zeroize + ?Sized>(Z)` (`lib.rs` lines 582–584). Its `Drop` impl,
which zeroizes the value when it goes out of scope, has no counterpart in the value model
(plan Section 4: zeroisation on drop is not established). -/
@[rust_type "zeroize::Zeroizing"]
structure zeroize.Zeroizing (Z : Type) : Type where
  /-- The wrapped value (the tuple field `.0`). -/
  inner : Z

/-! ## Types of the Phase 2 translation (plan steps S21, S26/S27)

The six external types that the Phase 2 translation (plan step S21) uses. Plan steps S26/S27
replaced the S21 placeholders by the models below (plan Section 18). Five are exact models of
the Rust type; `serde_json::Value` is an abstract type over an `opaque` carrier, because the
translated code only moves its values. -/

/-- [core::mem::maybe_uninit::MaybeUninit]
    Source: '/rustc/library/core/src/mem/maybe_uninit.rs', lines 355:0-355:24

**Model: the two fields of the Rust union** `pub union MaybeUninit<T> { uninit: (), value:
ManuallyDrop<T> }` (`maybe_uninit.rs` lines 355–358), as a choice between "no value" and an
initialised value. Why the type is here: it occurs only in the LLBC, in the signature of
`alloc::boxed::Box::new_uninit`, which Charon extracted as a dependency; Aeneas therefore
declares it in the template, but no generated Lean definition and no model mentions it.
Not modelled: a partly initialised value (the union's bytes may be partly written), which no
translated code observes. -/
@[rust_type "core::mem::maybe_uninit::MaybeUninit"]
inductive core.mem.maybe_uninit.MaybeUninit (T : Type) : Type where
  /-- No value has been written (the field `uninit`). -/
  | uninit : core.mem.maybe_uninit.MaybeUninit T
  /-- An initialised value (the field `value`; `ManuallyDrop<T>` is a transparent wrapper). -/
  | value (v : T) : core.mem.maybe_uninit.MaybeUninit T

/-- [core::net::ip_addr::Ipv4Addr]
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 74:0-74:19

**Model: the one field of the Rust struct** `pub struct Ipv4Addr { octets: [u8; 4] }`
(`ip_addr.rs` lines 74–76), the four octets in network order (the first octet is the leftmost
in dotted notation). The field is named `addrOctets` because the generated name of the method
`Ipv4Addr::octets` is `core.net.ip_addr.Ipv4Addr.octets`, which a field `octets` would
take. -/
@[rust_type "core::net::ip_addr::Ipv4Addr"]
structure core.net.ip_addr.Ipv4Addr : Type where
  /-- The four octets, most significant first. -/
  addrOctets : Std.Array Std.U8 4#usize

/-- [core::net::ip_addr::Ipv6Addr]
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 168:0-168:19

**Model: the eight 16-bit segments.** The Rust struct is `pub struct Ipv6Addr { octets: [u8;
16] }` (`ip_addr.rs` lines 168–170). Stated deviation of representation (plan Section 18): the
model stores the segments that `Ipv6Addr::segments` computes from the octets (lines 1529–1544:
segment `i` is the big-endian `u16` of octets `2i` and `2i + 1`). That map is a bijection
between `[u8; 16]` and `[u16; 8]`, and the translated code reads an address only through
`segments`, `is_loopback`, `is_unspecified` and `is_multicast`, whose models
(`Rmcp.FunsExternal`) are stated on the segments, so no result of a translated function
depends on the choice. The field is named `addrSegments` because a field `segments` would take
the generated name of the method `Ipv6Addr::segments`. -/
@[rust_type "core::net::ip_addr::Ipv6Addr"]
structure core.net.ip_addr.Ipv6Addr : Type where
  /-- The eight segments, most significant first. -/
  addrSegments : Std.Array Std.U16 8#usize

/-- The kinds of integer parsing error: Rust's `pub enum IntErrorKind` (`core/src/num/error.rs`
lines 88–123, `#[non_exhaustive]`), all six variants in source order. `i64::from_str` produces
only `Empty`, `InvalidDigit`, `PosOverflow` and `NegOverflow` (`core/src/num/mod.rs`, lines
1784–1875, `from_ascii_bytes_radix_impl`). A helper type of the model of `ParseIntError`: Aeneas did
not need the Rust type, so it has no generated name. -/
inductive ExtModel.IntErrorKind : Type where
  /-- The input is empty. -/
  | Empty
  /-- A byte that is not a decimal digit, or a sign alone or not in first position. -/
  | InvalidDigit
  /-- The value is above the maximum of the target type. -/
  | PosOverflow
  /-- The value is below the minimum of the target type. -/
  | NegOverflow
  /-- The value is zero, for a nonzero target type. -/
  | Zero
  /-- The value is not a power of two (conversion to an alignment). -/
  | NotAPowerOfTwo

/-- [core::num::error::ParseIntError]
    Source: '/rustc/library/core/src/num/error.rs', lines 69:0-69:24

**Model: the one field of the Rust struct** `pub struct ParseIntError { pub(super) kind:
IntErrorKind }` (`error.rs` lines 69–71), with `IntErrorKind` as `ExtModel.IntErrorKind`. -/
@[rust_type "core::num::error::ParseIntError"]
structure core.num.error.ParseIntError : Type where
  /-- The kind of the error (`ParseIntError::kind`, lines 130–132). -/
  kind : ExtModel.IntErrorKind

/-- [alloc::rcs::arc::Arc]
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 265:0-271:1

**Model: a structure holding the shared value.** The Rust struct (`rcs/arc.rs` lines 265–275)
holds a pointer to an `ArcInner<T> { strong, weak, data: T }` (lines 394–407) and the
allocator. The value model keeps `data` only: the reference counts, the pointer identity and the
allocator (only `Global`, a unit struct, occurs) are not modelled. The translated code never
mutates the shared value, so sharing is not observable in it. One stated consequence, in the
model of `PartialEq` (`Rmcp.FunsExternal`): the pointer-equality shortcut of Rust's `Arc`
equality for `T: Eq` is not represented. -/
@[rust_type "alloc::rcs::arc::Arc"]
structure alloc.rcs.arc.Arc (T : Type) : Type where
  /-- The shared value (the field `data` of `ArcInner`). -/
  data : T


/-! ## Types of the public `request_state.rs` API (R15 `new_with_keyring`)

The two entry types that `HashMap::entry` returns in `new_with_keyring`. Their only purpose in
the value model is to carry, through the backward functions that Aeneas generates for the
`&mut` borrow of the map, what the translated code does with the entry; the map itself is
rebuilt by the backward function of the model of `HashMap::entry` (`Rmcp.FunsExternal`). -/

/-- [std::collections::hash::map::OccupiedEntry]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1977:0-1982:1

**Model: the key and value of the occupied slot.** The Rust struct is `OccupiedEntry { base:
RustcOccupiedEntry<'a, K, V, A> }` (`map.rs` lines 1977–1984), i.e. hashbrown 0.17.1
`RustcOccupiedEntry { elem: Bucket<(K, V)>, table: &'a mut RawTable<(K, V), A> }`
(`src/rustc_entry.rs`): a pointer to the slot and the borrowed table. The model keeps the
slot's contents only. No translated function and no external model reads or changes an
occupied entry (`new_with_keyring` only matches `Entry::Occupied(_)`). -/
@[rust_type "std::collections::hash::map::OccupiedEntry" (mutRegions := #[0])]
structure std.collections.hash.map.OccupiedEntry (K : Type) (V : Type) (A : Type) : Type where
  /-- The key stored in the slot. -/
  key : K
  /-- The value stored in the slot. -/
  value : V

/-- [std::collections::hash::map::VacantEntry]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1999:0-2004:1

**Model: the key, and the value inserted through the entry.** The Rust struct is `VacantEntry {
base: RustcVacantEntry<'a, K, V, A> }` (`map.rs` lines 1999–2006), i.e. hashbrown 0.17.1
`RustcVacantEntry { hash: u64, key: K, table: &'a mut RawTable<(K, V), A> }`
(`src/rustc_entry.rs`). The hash and the borrowed table are not stored: the model of
`HashMap::entry` rebuilds the map from the original map and the final value of this entry.
`inserted` is `none` for the entry that `HashMap::entry` returns and `some v` after
`VacantEntry::insert` (in the backward function of the returned `&mut V`, `v` being the final
value of that reference); dropping a vacant entry without inserting leaves the map unchanged,
as in Rust (`rustc_entry` only reserves capacity, which the value model does not have). -/
@[rust_type "std::collections::hash::map::VacantEntry" (mutRegions := #[0])]
structure std.collections.hash.map.VacantEntry (K : Type) (V : Type) (A : Type) : Type where
  /-- The key the entry was created for (`RustcVacantEntry::key`). -/
  key : K
  /-- The value written into the new slot, if any. -/
  inserted : Option V

/-! ## Types of the public `skill.rs` API (K01–K20, translation patch 04)

The four external types that the skills targets reach (human decisions 2026-11-25). Each is a
structure of the fields of the Rust type, with the collapses stated in its docstring; none is
abstract. -/

/-- [core::array::iter::IntoIter]
    Source: '/rustc/library/core/src/array/iter.rs', lines 20:0-20:38

**Model: the array and the alive range.** The Rust struct is `IntoIter<T, N> { inner:
ManuallyDrop<InnerSized<T, N>> }` (`array/iter.rs` lines 20–22), i.e.
`PolymorphicIter<[MaybeUninit<T>; N]> { alive: IndexRange, data }`
(`array/iter/iter_inner.rs` lines 35–59) with the invariants `alive.start <= alive.end <= N`;
the elements `data[alive]` are initialised, the others have been moved out. The model keeps the
whole array (`MaybeUninit` and `ManuallyDrop` are transparent wrappers; the moved-out elements
are never read again, `alive` excludes them) and the two bounds of `alive` with both invariants.
Dropping the iterator (which drops `data[alive]`) has no counterpart in the value model. -/
@[rust_type "core::array::iter::IntoIter"]
structure core.array.iter.IntoIter (T : Type) (N : Std.Usize) : Type where
  /-- The array iterated over (`data`). -/
  data : Std.Array T N
  /-- `alive.start`: the index of the next element to yield. -/
  aliveStart : Nat
  /-- `alive.end`: one past the index of the last element not yet yielded. -/
  aliveEnd : Nat
  /-- `alive.start <= alive.end` (an invariant of `IndexRange`). -/
  aliveStart_le : aliveStart ≤ aliveEnd
  /-- `alive.end <= N`. -/
  aliveEnd_le : aliveEnd ≤ N.val

/-- [core::str::iter::Bytes]
    Source: '/rustc/library/core/src/str/iter.rs', lines 284:0-284:20

**Model: the byte-slice iterator inside.** The Rust struct is the tuple struct `pub struct
Bytes<'a>(pub(super) Copied<slice::Iter<'a, u8>>)` (`str/iter.rs` line 284), created by
`str::bytes` as `Bytes(self.as_bytes().iter().copied())` (`str/mod.rs` lines 1179–1181).
`Copied` is a transparent adapter (it holds the inner iterator only and copies each item), so
the model keeps the inner `slice::Iter<u8>` as the Aeneas library models it (the slice and the
index of the next element, `Aeneas/Std/SliceIter.lean`). -/
@[rust_type "core::str::iter::Bytes"]
structure core.str.iter.Bytes : Type where
  /-- The inner slice iterator (the field `.0` without the `Copied` wrapper). -/
  inner : core.slice.iter.Iter Std.U8

/-- [std::collections::hash::set::HashSet]
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 126:0-130:1

**Model: element list.** `elements` lists the elements of the set; `hash_builder` is the `S`
value and `alloc` the allocator. The Rust set is `HashSet { base: hashbrown::HashSet<T, S, A> }`
(lines 126–130), i.e. hashbrown 0.17.1 `HashSet { map: HashMap<T, (), S, A> }` (`src/set.rs`):
the model is the `HashMap` model (`std.collections.hash.map.HashMap`) with unit values left out.
The order of `elements` carries no meaning: the iteration order of a Rust `HashSet` is
unspecified (it depends on the random `RandomState` keys), and the translated code only calls
`HashSet::with_capacity`, `HashSet::insert` and, since translation patch 25, `HashSet::new`,
`contains` and `remove`, since translation patch 28 `HashSet::len` (and the opaque
`prim::visible_tools` and `prim::extend_names`, and since patch 28 `prim::split_space_set` and
`prim::all_scope_tokens`, whose models build, read and extend `elements` without depending on their
order), whose results do not reveal the table order.
Review rule (lead decision 2026-11-25): no statement may depend on the order of `elements`;
statements about a set speak only of membership (`x ∈ s.elements`), of the `bool` that `insert`
returns, and of quantities that do not depend on the order (such as the length). The Rust
invariant "no two elements are equal" is not part of the type (as for `HashMap`);
`HashSet::insert` adds an element only if no equal element is present, so every set built from
`with_capacity` by `insert`, or by `prim::split_space_set`, which keeps each part once, satisfies
it. A statement about EM03 states its `some` result only up to order (membership with `Nodup`, or
`Perm`), never as an equality of `elements` (human decision EMD8). -/
@[rust_type "std::collections::hash::set::HashSet"]
structure std.collections.hash.set.HashSet (T : Type) (S : Type) (A : Type) : Type where
  /-- The `BuildHasher` value of the set (`hash_builder` in hashbrown). -/
  hash_builder : S
  /-- The allocator of the table. -/
  alloc : A
  /-- The elements (listed in insertion order in the model; the order carries no meaning). -/
  elements : List T

/-- [serde_json::map::Map]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 34:0-34:20

**Model: the entries of the `BTreeMap` in key order.** The Rust struct is `pub struct Map<K, V>
{ map: MapImpl<K, V> }` (`map.rs` lines 34–36) with `MapImpl = BTreeMap<K, V>` (line 39; the
`preserve_order` feature, which would select `IndexMap`, is not enabled in the translated
configuration: `serde_json` 1.0.157 resolves without `indexmap`). `entries` lists the key-value
pairs in the order in which the `BTreeMap` iterates them, ascending by key in Rust's `String`
order (the byte order of the UTF-8 encodings, `ExtModel.bytesLt`), with pairwise distinct keys,
so that each Rust map has exactly one model value (lead decision 2026-11-25). The node structure
of the B-tree is not modelled. The invariant is not part of the type (as for `HashMap`): the
models of `Map::new` (`[]`) and `Map::insert` (`ExtModel.mapInsert`, insertion at the sorted
position) keep it, so every map built by them satisfies it (proved in
`Proofs.External.Skill`). -/
@[rust_type "serde_json::map::Map"]
structure serde_json.map.Map (K : Type) (V : Type) : Type where
  /-- The key-value pairs, ascending by key. -/
  entries : List (K × V)

/-! ## Types of the `metadata_resolver.rs` address policy (N01, N03–N11, translation patch 05)

The external types that the address-policy targets reach (human decisions 2026-11-25). The two
socket-address types are structures of the fields of the Rust types; `url::Url` and the
`rmcp` newtype `Lookup` (created by translation patch 05, opaque in the Charon settings) are
abstract types over `opaque` carriers, which add no axiom. The enums `url::host::Host` and
`url::parser::ParseError` are translated from the source of `url 2.5.9` (`Rmcp.Types`). -/

/-- [core::net::socket_addr::SocketAddrV4]
    Source: '/rustc/library/core/src/net/socket_addr.rs', lines 81:0-81:23

**Model: the two fields of the Rust struct** `pub struct SocketAddrV4 { ip: Ipv4Addr, port: u16
}` (`socket_addr.rs` lines 79–84). The fields are named `addrIp` and `addrPort` because the
generated names of the methods `SocketAddrV4::ip` and `SocketAddrV4::port` would be
`core.net.socket_addr.SocketAddrV4.ip` and `….port` (as for `Ipv4Addr.addrOctets`). -/
@[rust_type "core::net::socket_addr::SocketAddrV4"]
structure core.net.socket_addr.SocketAddrV4 : Type where
  /-- The IPv4 address (`ip`). -/
  addrIp : core.net.ip_addr.Ipv4Addr
  /-- The port (`port`). -/
  addrPort : Std.U16

/-- [core::net::socket_addr::SocketAddrV6]
    Source: '/rustc/library/core/src/net/socket_addr.rs', lines 147:0-147:23

**Model: the four fields of the Rust struct** `pub struct SocketAddrV6 { ip: Ipv6Addr, port:
u16, flowinfo: u32, scope_id: u32 }` (`socket_addr.rs` lines 145–152), named with the prefix
`addr` as for `SocketAddrV4`. -/
@[rust_type "core::net::socket_addr::SocketAddrV6"]
structure core.net.socket_addr.SocketAddrV6 : Type where
  /-- The IPv6 address (`ip`). -/
  addrIp : core.net.ip_addr.Ipv6Addr
  /-- The port (`port`). -/
  addrPort : Std.U16
  /-- The flow label (`flowinfo`). -/
  addrFlowinfo : Std.U32
  /-- The scope identifier (`scope_id`). -/
  addrScopeId : Std.U32

/-- The carrier of `url.Url`: a parsed URL (`url-2.5.9/src/lib.rs`, `pub struct Url`, lines
226–249: the serialization and the offsets and kinds of its components). **Opaque** (human
decision 2026-11-25): the URL parser is not modelled; the translated code reads a `Url` only
through `Url::host` and `Url::host_str`, whose models (`Rmcp.FunsExternal`) are opaque functions
of it. -/
opaque ExtModel.UrlCarrier : Type

/-- [url::Url]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 227:0-227:14

**Model: an abstract type** (plan Section 18, "Opaque values"), the `opaque` carrier
`ExtModel.UrlCarrier`. Since translation patch 05 only this type of the `url` crate is opaque in
the Charon settings (`"url::Url"` instead of `"url"`), so that `url::host::Host` and
`url::parser::ParseError` are translated. A statement can relate the results of `Url::parse`,
`Url::host` and `Url::host_str` only through hypotheses about the opaque functions
`ExtModel.urlParse`, `ExtModel.urlHost` and `ExtModel.urlHostStr` (human decision 2026-11-25:
laws as premises of the specs that need them). The `@[rust_type]` attribute needs a definition,
not an `opaque` constant, hence the `def` over the carrier. -/
@[rust_type "url::Url"]
def url.Url : Type := ExtModel.UrlCarrier

/-- The carrier of `transport.auth.metadata_resolver.Lookup`: an opaque type together with the
fact that it has an element (`NonemptyType`; `prim::system_lookup` returns one). Opaque, adds no
axiom. -/
opaque ExtModel.LookupCarrier : NonemptyType

/-- [rmcp::transport::auth::metadata_resolver::Lookup]
    Source: 'crates/rmcp/src/transport/auth/metadata_resolver.rs', lines 102:0-102:32

**Model: an abstract type.** The Rust type is the newtype `struct Lookup(Arc<dyn Resolve>)` that
translation patch 05 adds (hunk H1; Aeneas cannot translate the trait object `dyn Resolve`), the
DNS resolver that `MetadataAddressResolver` filters; it is opaque in the Charon settings. The
translated targets only store and move a `Lookup` (the field `lookup` of
`MetadataAddressResolver`); it is called only by the async `resolve`, which is not translated
(unverified glue). Nonempty because `prim::system_lookup` returns one
(`ExtModel.systemLookup`, `Rmcp.FunsExternal`). -/
def transport.auth.metadata_resolver.Lookup : Type := ExtModel.LookupCarrier.type

/-- A `Lookup` exists (the carrier's property). -/
instance transport.auth.metadata_resolver.instNonemptyLookup :
    Nonempty transport.auth.metadata_resolver.Lookup :=
  ExtModel.LookupCarrier.property

/-! ## Types of the elicitation schema builders (X01–X75, translation patch 08) -/

/-- [alloc::collections::btree::map::BTreeMap]
    Source: '/rustc/library/alloc/src/collections/btree/map.rs', lines 189:0-193:1
    Name pattern: [alloc::collections::btree::map::BTreeMap]
    Visibility: public

**Model: the entries of the map in key order** (as `serde_json.map.Map`, whose Rust type is a
`BTreeMap<String, Value>`). The Rust struct holds the root node, the length and the allocator
(lines 189–203). `entries` lists the key-value pairs in the order in which the `BTreeMap`
iterates them, ascending by the `Ord` instance of `K` with which the map is used (for `String`
keys, the byte order of the UTF-8 encodings, `ExtModel.bytesCmp`), with pairwise distinct keys,
so that each Rust map has exactly one model value (human decision XD1, 2026-11-28). The node
structure and the allocator `A` (always `Global` in the translation) are not modelled. The
invariant is not part of the type (as for `serde_json.map.Map`): the models of
`BTreeMap::default` (`[]`) and `BTreeMap::insert` (`ExtModel.btreeInsert`, insertion at the
sorted position) keep it for a lawful `Ord` (proved for `String` keys in
`Proofs.External.ElicitationSchema`). -/
@[rust_type "alloc::collections::btree::map::BTreeMap"]
structure alloc.collections.btree.map.BTreeMap (K : Type) (V : Type) (A : Type) : Type where
  /-- The key-value pairs, ascending by key. -/
  entries : List (K × V)

/-! ## Floating-point types (human decision XD3, 2026-11-28)

The pinned Aeneas library defines no type for Rust's `f32` and `f64`, yet Aeneas prints them as
`F32` and `F64` in the generated `Rmcp.Types` (the field `priority : Option F32` of
`model.annotated.Annotations`, and `minimum`, `maximum`, `default : Option F64` of
`model.elicitation_schema.NumberSchema`). They are declared here, at the root (where the
generated code, inside `namespace rmcp`, finds them), as abstract types over `opaque` carriers,
which add no axiom. No translated target and no external model creates, reads or compares a
float: the targets X01–X75 only move the `Option` fields of `NumberSchema` and `Annotations`
values they receive (the `f64` builders of `NumberSchema` are not targets). No statement may
inspect a value of these types (there is nothing to inspect: no operation is declared). The
library `Rmcp` is built with `autoImplicit = false` (`formal/lakefile.toml`), so a type name
missing in the translation is an error and not an automatically bound variable, as these two
were before. -/

/-- The carrier of `F64`: a Rust `f64` (IEEE 754 binary64), an opaque type together with the fact
that it has an element (`NonemptyType`, as `ExtModel.LookupCarrier`; every IEEE 754 format has
values). **Opaque**: never created, read or compared by the translated code or a model. Adds no
axiom. -/
opaque ExtModel.F64Carrier : NonemptyType

/-- Rust's `f64`, which the pinned Aeneas prints as `F64` without defining it (human decision
XD3). **Model: an abstract type** over the `opaque` carrier `ExtModel.F64Carrier`; the
translated targets only move values of it (the `Option F64` fields of `NumberSchema`). -/
def F64 : Type := ExtModel.F64Carrier.type

/-- An `F64` exists (the carrier's property). -/
instance instNonemptyF64 : Nonempty F64 :=
  ExtModel.F64Carrier.property

/-- The carrier of `F32`: a Rust `f32` (IEEE 754 binary32), an opaque type together with the fact
that it has an element (`NonemptyType`, as `ExtModel.LookupCarrier`; every IEEE 754 format has
values). **Opaque**: never created, read or compared by the translated code or a model. Adds no
axiom. -/
opaque ExtModel.F32Carrier : NonemptyType

/-- Rust's `f32`, which the pinned Aeneas prints as `F32` without defining it (human decision
XD3). **Model: an abstract type** over the `opaque` carrier `ExtModel.F32Carrier`; the
translated code only moves values of it (the field `priority : Option F32` of
`model.annotated.Annotations`). -/
def F32 : Type := ExtModel.F32Carrier.type

/-- An `F32` exists (the carrier's property). -/
instance instNonemptyF32 : Nonempty F32 :=
  ExtModel.F32Carrier.property

/-! ## Types of the `meta.rs` `_meta` helpers (Y01–Y27, translation patch 09, human decision YD1)

`serde_json` stays opaque in the Charon settings (signatures only). `serde_json::Value`, until
patch 09 an abstract type over an `opaque` carrier whose values the translated code only moved,
is a mirror of the Rust enum, so that `Value::as_str`, `Value::String` (wrapped in
`meta::prim::string_value`) and the serde wrappers of `meta::prim` have exact models
(`Rmcp.FunsExternal`, section "`_meta` helpers"). Every earlier use of `Value` only moves values
(`ErrorData.data`, the values of `serde_json::Map`); no earlier model or proof inspects one. -/

/-- [serde_json::number::Number]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/number.rs', lines 22:0-22:17

**Model: the private enum `N`** of `pub struct Number { n: N }` (`number.rs` lines 22–34)
without the feature `arbitrary_precision`, which the translated configuration does not enable
(there `serde_json` 1.0.157 has the features `default`, `std` and `alloc` only, by `cargo tree
-e normal,features -i serde_json`; see the note below):
`posInt u` is `N::PosInt(u)`, a non-negative integer; `negInt i` is `N::NegInt(i)`, "Always
less than zero" (line 30); `float f` is `N::Float(f)`, "Always finite" (line 32). These two
invariants are not part of the type (as for `HashMap`); the models that build numbers keep them
(`ExtModel.numberOfI64` builds `negInt` only for a negative value; no model builds a float).
`F64` is the opaque carrier of decision XD3 (the float rule): no float value is modelled.
Note on evidence: the crate's dev-dependencies enable `serde_json/arbitrary_precision`
(`crates/rmcp/Cargo.toml`), so `cargo test` of rmcp runs with a decimal-string `Number`; the
Rust evidence of the models that inspect numbers is chosen to hold in both representations and
was also run without the feature (`trusted/evidence/README.md`). -/
@[rust_type "serde_json::number::Number"]
inductive serde_json.number.Number : Type where
  /-- A non-negative integer (`N::PosInt`). -/
  | posInt (u : Std.U64)
  /-- A negative integer (`N::NegInt`). -/
  | negInt (i : Std.I64)
  /-- A finite float (`N::Float`). -/
  | float (f : F64)

/-- [serde_json::value::Value]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/value/mod.rs', lines 116:0-116:14

**Model: the Rust enum, constructor for constructor, with the Rust variant names**
(`pub enum Value { Null, Bool(bool), Number(Number), String(String), Array(Vec<Value>),
Object(Map<String, Value>) }`, lines 116–176), with `serde_json::Map` the sorted-entries model
above and `Number` the model of `N` above. A nested inductive type (through `alloc.vec.Vec` and
`serde_json.map.Map`). Exact: every Rust value has one model value and conversely, up to the
invariants of `Number` and `Map` (sorted distinct keys), which the type does not carry. -/
@[rust_type "serde_json::value::Value"]
inductive serde_json.value.Value : Type where
  /-- `Value::Null`. -/
  | Null
  /-- `Value::Bool(b)`. -/
  | Bool (b : Bool)
  /-- `Value::Number(n)`. -/
  | Number (n : serde_json.number.Number)
  /-- `Value::String(s)`. -/
  | String (s : String)
  /-- `Value::Array(v)`. -/
  | Array (v : alloc.vec.Vec serde_json.value.Value)
  /-- `Value::Object(m)`. -/
  | Object (m : serde_json.map.Map String serde_json.value.Value)

/-! ## Iterators of `serde_json::Map` (PA01–PA10, translation patch 30)

The x-mcp-header annotation checks of `mcp_headers.rs` iterate the entries and the values of a
`serde_json::Map` from the front: the recursions of translation patch 30 (hunks C and O) call
`Iterator::next` of `Iter` and `Values` (human decision PAD2 of 2026-12-25, signed off by PAD12). -/

/-- [serde_json::map::Iter]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 1068:0-1068:19

**Model: the entries not yet returned, in key order.** The Rust struct is `pub struct Iter<'a> {
iter: IterImpl<'a> }` (lines 1068–1070) with `IterImpl<'a> = btree_map::Iter<'a, String, Value>`
(lines 1072–1073; `preserve_order` is not enabled, see `serde_json.map.Map`). `Map::iter` creates
it over the whole map (lines 313–317), and `Iterator::next` delegates to `btree_map::Iter::next`
(`delegate_iterator!`, lines 577–584, invoked at line 1077), which returns each entry once, in
ascending key order, then `None` (it is a `FusedIterator`). The front and back B-tree handles and
the remaining length are not modelled: the translated code calls `next` only (no `next_back`,
`len` or `size_hint`), so the entries still to come are all it can observe. Exact for front
iteration. -/
@[rust_type "serde_json::map::Iter"]
structure serde_json.map.Iter : Type where
  /-- The entries not yet returned, ascending by key. -/
  rest : List (String × serde_json.value.Value)

/-- [serde_json::map::Values]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 1150:0-1150:21

**Model: the values not yet returned, in key order.** The Rust struct is `pub struct Values<'a> {
iter: ValuesImpl<'a> }` (lines 1150–1152) with `ValuesImpl<'a> = btree_map::Values<'a, String,
Value>` (lines 1154–1155). `Map::values` creates it over the whole map (lines 337–341), and
`Iterator::next` delegates to `btree_map::Values::next` (`delegate_iterator!`, invoked at line
1159), which returns the value of each entry once, in ascending key order, then `None`. As for
`serde_json.map.Iter`, only front iteration is translated. Exact for front iteration. -/
@[rust_type "serde_json::map::Values"]
structure serde_json.map.Values : Type where
  /-- The values not yet returned, in the key order of their entries. -/
  rest : List serde_json.value.Value

/-! ## Types of the `task.rs` Tasks API (Q01–Q16, translation patch 10, human decision QD1)

The enum `InputRequest` of `model/mrtr.rs` is opaque in the Charon settings (the type only,
decision QD1): an abstract type over an `opaque` carrier, as `Lookup` above. -/

/-- The carrier of `model.mrtr.InputRequest`: an opaque type together with the fact that it has
an element (`NonemptyType`; e.g. `InputRequest::ListRoots` of the request `roots/list`, which the
QD tests build). Opaque, adds no axiom. -/
opaque ExtModel.InputRequestCarrier : NonemptyType

/-- [rmcp::model::mrtr::InputRequest]
    Source: 'crates/rmcp/src/model/mrtr.rs', lines 66:0-73:1
    Visibility: public

**Model: an abstract type.** The Rust type is the untagged enum `InputRequest {
CreateMessage(CreateMessageRequest), Elicitation(ElicitRequest), ListRoots(ListRootsRequest) }`
(`mrtr.rs` lines 66–73), whose request envelopes carry `Extensions`, a map of `Box<dyn ..>` trait
objects (`model/extension.rs` lines 14 and 43–47), which Aeneas cannot translate ("Dynamic trait
types are not supported yet"); it is opaque in the Charon settings (decision QD1). The targets Q06,
Q08, Q09 and Q12 move `InputRequests = BTreeMap<String, InputRequest>` maps (`mrtr.rs` line 91; the
payload `TaskPayload::InputRequired`, the field `input_requests` of `DetailedTaskWire`, and the
`DetailedTask` of `GetTaskResult`); Q05 and Q07 only read the variant or the status; none inspects,
compares or clones an `InputRequest`. Q09 takes the wire by value and drops the fields that do not
match the status (the `InputRequests` map unless the status is `input_required`, the
`result`/`error` objects, and the whole wire on the `Err` path), and Q11 drops the previous `_meta`.
Drop glue is not modelled (stated exception, `formal/docs/TRUSTED_BASE.md`): dropping an
`InputRequest` runs
the destructors of its `Extensions` values, and dropping a deeply nested `serde_json::Value`
recurses. -/ def model.mrtr.InputRequest : Type := ExtModel.InputRequestCarrier.type

/-- An `InputRequest` exists (the carrier's property). -/
instance model.mrtr.instNonemptyInputRequest : Nonempty model.mrtr.InputRequest :=
  ExtModel.InputRequestCarrier.property

/-! ## Types of the second half of `model.rs` (MH01–MH39, translation patch 21, human decision MHD2)

The type `Extensions` of `model/extension.rs` is opaque in the Charon settings (the type only,
human decision MHD2, 2026-12-05, as `InputRequest` above, decision QD1): an abstract type over an
`opaque` carrier. Needed by the
targets MH32 `ClientRequest::method`, MH38 and MH39 (`TryInto<CancelledNotification>` of
`ServerNotification` and `ClientNotification`), whose enums carry request and notification
envelopes with an `extensions` field, and by the protocol-header checks PH01–PH11, which reach the
same envelopes (PHD1). -/

/-- The carrier of `model.extension.Extensions`: an opaque type together with the fact that it has
an element (`NonemptyType`; `Extensions::new()`, `model/extension.rs` lines 50–54, returns one).
Opaque, adds no axiom. -/
opaque ExtModel.ExtensionsCarrier : NonemptyType

/-- [rmcp::model::extension::Extensions]
    Source: 'crates/rmcp/src/model/extension.rs', lines 43:0-47:1
    Visibility: public

**Model: an abstract type.** The Rust type is `struct Extensions { map: Option<Box<AnyMap>> }`
with `AnyMap = HashMap<TypeId, Box<dyn AnyClone + Send + Sync>, BuildHasherDefault<IdHasher>>`
(`model/extension.rs` lines 14 and 43–47), a map of trait objects, which Aeneas cannot translate
("Dynamic trait types are not supported yet", measured); it is opaque in the Charon settings
(human decision MHD2). The targets reach request and notification envelopes that carry an
`Extensions` (the field `extensions` of `Request`, `RequestNoParam`, `RequestOptionalParam`,
`Notification`, `NotificationNoParam`, `CustomRequest` and `CustomNotification`): MH32
`ClientRequest::method` borrows the envelope and reads only its field `method`; MH38 and MH39 move
the envelope (into `Ok` or back into `Err`) unchanged. The protocol-header checks PH02, PH04, PH08
and PH09 (human decision PHD1) read one value of it, the stored `RequestMetaObject` of a client
request, only through `prim::request_meta` of translation patch 27 (hunk M), whose model uses the
opaque `ExtModel.extensionsRequestMeta` (PHD2, PHD15). PH11 reads it too, with a legacy
`MetaObject` stored next to it (and, for a notification, the stored `NotificationMetaObject`),
inside the serialization of the message (`model/serde_impl.rs` lines 123–158: `merge_legacy_meta`,
`request_meta` and `notification_meta`, used by the `Serialize` impls of the envelopes, for requests
at lines 187, 227, 269 and 409), that is, within the opaque `ExtModel.toolsCallName` and
`ExtModel.standardHeadersOutcome`. None compares, clones or builds an `Extensions`. Drop glue is not
modelled (stated exception, `formal/docs/TRUSTED_BASE.md`): dropping an envelope runs the
destructors of the `Box<dyn AnyClone + Send + Sync>` values of its `Extensions` (arbitrary user
types inserted with `Extensions::insert`); no target drops an envelope (MH38 and MH39 return it in
both arms, MH32 and the PH targets only borrow it). -/
def model.extension.Extensions : Type := ExtModel.ExtensionsCarrier.type

/-- An `Extensions` exists (the carrier's property). -/
instance model.extension.instNonemptyExtensions : Nonempty model.extension.Extensions :=
  ExtModel.ExtensionsCarrier.property

/-! ## Types of the `annotated.rs` builders (AN01–AN05, no translation patch, human decision AND5)

`chrono` is opaque in the Charon settings (signatures only). AN03 `Annotations::with_timestamp`
takes a `DateTime<Utc>` and calls `DateTime::to_rfc3339`, AN04 `with_timestamp_now` calls
`Utc::now`; the translation names `DateTime<Utc>` and the trait instance `TimeZone for Utc`,
whose method signatures name `NaiveDate`, `NaiveDateTime`, `FixedOffset` and `LocalResult`.
Each is a `structure` or `inductive` here, with no `opaque` carrier: `Utc`, `FixedOffset` and
`LocalResult` field for field (a unit struct, the one `i32` of the struct, the public enum),
exact up to the stated exceptions (`FixedOffset` does not carry chrono's bound
`|offset| < 86 400` s; `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"), `DateTime` by its two fields, and `NaiveDateTime` and `NaiveDate` by public
observables of chrono (`and_utc().timestamp()` with `timestamp_subsec_nanos()`, and
`Datelike::num_days_from_ce()`) instead of their private packed fields. Only the clock reading
and the RFC 3339 text are `opaque` constants
(`ExtModel.nowSubmilliNanos`, `ExtModel.rfc3339`, `Rmcp.FunsExternal`). -/

/-- [chrono::offset::utc::Utc]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 52:0-52:14

**Model: the unit struct** `pub struct Utc;` (`utc.rs` line 52). Exact: one value. -/
@[rust_type "chrono::offset::utc::Utc"]
structure chrono.offset.utc.Utc : Type where

/-- [chrono::offset::fixed::FixedOffset]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/fixed.rs', lines 30:0-30:22

**Model: the one field of the Rust struct** `pub struct FixedOffset { local_minus_utc: i32 }`
(`fixed.rs` lines 30–32), the offset in seconds (public as `FixedOffset::local_minus_utc()`).
The field is named `offsetLocalMinusUtc` because the generated name of that method would be
`chrono.offset.fixed.FixedOffset.local_minus_utc`. The invariant `-86_400 < local_minus_utc <
86_400` (`FixedOffset::east_opt`, lines 62–68) is not part of the type (as for `HashMap`); the
one model that builds an offset (`Utc::fix`) builds `0`. -/
@[rust_type "chrono::offset::fixed::FixedOffset"]
structure chrono.offset.fixed.FixedOffset : Type where
  /-- The offset of local time from UTC in seconds (`local_minus_utc`). -/
  offsetLocalMinusUtc : Std.I32

/-- [chrono::offset::LocalResult]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/mod.rs', lines 81:0-81:23

**Model: the Rust enum, constructor for constructor, with the Rust variant names**
(`pub enum LocalResult<T> { Single(T), Ambiguous(T, T), None }`, `offset/mod.rs` lines 81–95).
Exact. -/
@[rust_type "chrono::offset::LocalResult"]
inductive chrono.offset.LocalResult (T : Type) : Type where
  /-- `LocalResult::Single(t)`. -/
  | Single (t : T)
  /-- `LocalResult::Ambiguous(earliest, latest)`. -/
  | Ambiguous (earliest latest : T)
  /-- `LocalResult::None`. -/
  | None

/-- [chrono::naive::date::NaiveDate]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/naive/date/mod.rs', lines 102:0-102:20

**Model: the day number** `Datelike::num_days_from_ce()` (public, `src/traits.rs` lines
252–267; 1 for January 1 of year 1 in the proleptic Gregorian calendar), instead of the
private packed field `yof: NonZeroI32` ((year << 13) | ordinal and flags, lines 102–104): a
stated change of representation (as `Ipv6Addr`). Within chrono's range the day number
determines the date and conversely. The type is wider than the Rust type (an `Int`, chrono's
range is about ±262 000 years); no translated target and no model builds or reads a `NaiveDate`
(it only appears in the signatures of `TimeZone for Utc`, whose models ignore it). -/
@[rust_type "chrono::naive::date::NaiveDate"]
structure chrono.naive.date.NaiveDate : Type where
  /-- The day number from the common era (`num_days_from_ce()`). -/
  dateDaysFromCe : Int

/-- [chrono::naive::datetime::NaiveDateTime]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/naive/datetime/mod.rs', lines 76:0-76:24

**Model: the Unix timestamp and the sub-second nanoseconds** of the date and time read as UTC
(`and_utc().timestamp()` and `and_utc().timestamp_subsec_nanos()`, both public), instead of the
private fields `date: NaiveDate, time: NaiveTime` (lines 76–79; `NaiveTime { secs: u32, frac:
u32 }`): a stated change of representation (as `Ipv6Addr`). Within chrono's range the pair
determines the value and conversely; a leap second is a sub-second count from `1_000_000_000` up
to `1_999_999_999` at a timestamp whose second of the minute is 59 (chrono's representation of
leap seconds, `naive/time/mod.rs`). The type is wider than the Rust type (an `Int` and a `Nat`):
values outside chrono's range, and leap-second counts at other seconds, have no Rust
counterpart. The only model that builds a value is `Utc::now` (a sub-second count below
`1_000_000_000`); no model reads one except the opaque `ExtModel.rfc3339`. -/
@[rust_type "chrono::naive::datetime::NaiveDateTime"]
structure chrono.naive.datetime.NaiveDateTime : Type where
  /-- Whole seconds since 1970-01-01T00:00:00 read as UTC (`and_utc().timestamp()`). -/
  utcTimestamp : Int
  /-- Nanoseconds past that second (`and_utc().timestamp_subsec_nanos()`). -/
  utcSubsecNanos : Nat

/-- [chrono::datetime::DateTime]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/datetime/mod.rs', lines 56:0-56:33

**Model: the two fields of the Rust struct** `pub struct DateTime<Tz: TimeZone> { datetime:
NaiveDateTime, offset: Tz::Offset }` (`datetime/mod.rs` lines 56–59), with the parameter
`Clause0_Offset` for `Tz::Offset` as the translation passes it (for `Utc`, `Utc`); `datetime` is
the date and time in UTC (the model `NaiveDateTime` above). The fields are named `dtUtc` and
`dtOffset` because the generated name of the method `DateTime::offset` would be
`chrono.datetime.DateTime.offset`. Exact up to the representation of `NaiveDateTime`. -/
@[rust_type "chrono::datetime::DateTime"]
structure chrono.datetime.DateTime (Tz : Type) (Clause0_Offset : Type) : Type where
  /-- The date and time in UTC (`datetime`). -/
  dtUtc : chrono.naive.datetime.NaiveDateTime
  /-- The offset (`offset: Tz::Offset`). -/
  dtOffset : Clause0_Offset

/-! ## Types of the transport targets (TR01–TR44, patch 23, human decisions of 2026-12-08)

The targets of the transport cycle (scope M) name types of `bytes`, `http` and `http-body-util`.
Exact structures or inductives: `Bytes` (its bytes), `HeaderName` (its lowercase text),
`HeaderValue`, `HeaderMap` (its pairs in `iter` order), `InvalidHeaderValue`, `ToStrError`,
`StatusCode`, `Builder` and `Response` (with the head `ExtModel.ResponseParts`), `http::Error`,
`InvalidUri` and, since human decision HVD3 of 2026-12-17, `Authority` (its text). Abstract types
over `opaque` carriers: `Uri` (human decision TRD3: the URI parser is not modelled; the allowlist
logic of the targets is translated and stays exact), `BoxBody` (TRD2: HTTP response bodies are
opaque values under the no-content rule) and the `AnyMap` of `http::Extensions` (no target builds,
reads or moves one). The structure `Bytes` carries this file's one linter exception: its Aeneas name
repeats `bytes`. -/

set_option linter.dupNamespace false in
/-- [bytes::bytes::Bytes]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/bytes-1.12.2/src/bytes.rs', lines 101:0-101:16

**Model: the bytes the value views.** The Rust struct is a pointer, a length and a shared
"trait object" (`ptr`, `len`, `data`, `vtable`, `bytes.rs` lines 101–107) that views `len` bytes
of a shared buffer. The value model keeps the viewed bytes (`as_slice()`); the sharing and the
`vtable` (static, promotable or shared storage) are not modelled. No target reads or builds a
`Bytes` directly. The models use it as the field `inner` of a `HeaderValue`: the model of
`HeaderValue::from_str` builds one from the bytes of the text (`HeaderValue::from_str`,
`http-1.6.0/src/header/value.rs` lines 105–111, passes the closure `|s|
Bytes::copy_from_slice(s.as_bytes())` of line 108 to `try_from_generic`, lines 216–233, which
stores its result as `inner` after the byte check; `Bytes::copy_from_slice`, `bytes.rs` lines
347–349), and `ExtModel.headerValueText?` (the models of
`HeaderValue::to_str`, of `get_header` and of the `Accept` reads of patch 23) reads its bytes. It
is also the data type of the response bodies of TR14 (`BoxBody<Bytes, Infallible>`, built in the
`prim` functions of hunks V1 and V3 of patch 23). -/
@[rust_type "bytes::bytes::Bytes"]
structure bytes.bytes.Bytes : Type where
  /-- The viewed bytes (`as_slice()`). -/
  data : Slice Std.U8

/-- [http::header::name::HeaderName]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines 33:0-33:21

**Model: the lowercase text of the name** (`HeaderName::as_str`, `name.rs` lines 1272–1277),
instead of the private `inner: Repr<Custom>` (lines 32–47: `Standard(StandardHeader)` for the
81 names of the `standard_headers!` table, lines 167–989, `Custom(ByteStr)` for every other
name): a stated change of representation (as `Ipv6Addr`). Every constructor of `http` stores
one of the 81 standard texts as `Standard` and no other text (`from_static`, lines 1240–1266;
`parse_hdr`, lines 1073–1107, which tries `StandardHeader::from_bytes` first), so the text
determines the `Repr` and conversely; the derived `PartialEq` and `Hash` are functions of the
text (`ExtModel.headerNameHashBytes`, `Rmcp.FunsExternal`). The invariants (a nonempty text of
at most 65 535 lowercase `tchar` bytes, `HEADER_CHARS`, lines 1009–1037) are not part of the
type (as for `FixedOffset`). -/
@[rust_type "http::header::name::HeaderName"]
structure http.header.name.HeaderName : Type where
  /-- The lowercase text of the name (`as_str()`). -/
  text : Str

/-- [http::header::value::HeaderValue]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/value.rs', lines 21:0-21:22

**Model: the two fields of the Rust struct** `pub struct HeaderValue { inner: Bytes,
is_sensitive: bool }` (`value.rs` lines 20–24). The second field is named `sensitive` because the
generated name of the method `HeaderValue::is_sensitive` would be
`http.header.value.HeaderValue.is_sensitive`. Exact. -/
@[rust_type "http::header::value::HeaderValue"]
structure http.header.value.HeaderValue : Type where
  /-- The value's bytes (`inner`). -/
  inner : bytes.bytes.Bytes
  /-- Whether the value is marked sensitive (`is_sensitive`). -/
  sensitive : Bool

/-- [http::header::value::InvalidHeaderValue]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/value.rs', lines 28:0-28:29

**Model: the Rust struct** `pub struct InvalidHeaderValue { _priv: () }` (`value.rs` lines
28–30), one value. Exact. -/
@[rust_type "http::header::value::InvalidHeaderValue"]
structure http.header.value.InvalidHeaderValue : Type where

/-- [http::header::value::ToStrError]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/value.rs', lines 37:0-37:21

**Model: the Rust struct** `pub struct ToStrError { _priv: () }` (`value.rs` lines 37–39), one
value. Exact. -/
@[rust_type "http::header::value::ToStrError"]
structure http.header.value.ToStrError : Type where

/-- [http::header::map::HeaderMap]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/map.rs', lines 87:0-87:37

**Model: the name-value pairs in `iter` order, one pair per value.** The Rust struct is a
Robin Hood hash table (`indices: Box<[Pos]>`), the first value of each name in `entries:
Vec<Bucket<T>>` and the further values of a name in a linked list of `extra_values`, held with the
`Danger` state in the lazily allocated cold part `cold: Option<Box<Cold<T>>>` (`map.rs` lines
87–93, the field at line 92; `struct Cold`, lines 280–283; the implementation notes, lines
95–117). The model keeps what the public API
observes: the pairs in the order of `HeaderMap::iter`, that is the names in the order of
`entries`, each followed by all its values in their `get_all` order (`get_all` at line 940), so
the first pair of a name holds the value `get` returns. The hash table, the capacity and the
`Danger` state are not modelled; they change neither the values nor their order. The
translated targets read a map (`get`, `get_all` in the `prim` functions of patch 23), and HV01
builds one: `Builder::header` (`ExtModel.appendHeader`, `Rmcp.FunsExternal`) adds one pair to the
map of `Response::builder()`. That map, in `ExtModel.defaultResponseParts` (same file), is the empty
one, `entries := []`, the `HeaderMap::default()` of `Parts::new` (`response.rs` lines 497–505;
`map.rs` lines 512–519: no entry). -/
@[rust_type "http::header::map::HeaderMap"]
structure http.header.map.HeaderMap (T : Type) : Type where
  /-- The name-value pairs, one per value, in `iter` order. -/
  entries : List (http.header.name.HeaderName × T)

/-- [http::status::StatusCode]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/status.rs', lines 45:0-45:21

**Model: the code as a `u16` with its range.** The Rust struct is `pub struct
StatusCode(NonZeroU16)` (`status.rs` lines 44–45); every constructor checks `100..=999` (`from_u16`,
lines 73–80), and every constant of `status_codes!` (lines 300–324, invoked at line 326) is in that
range: the invariant that `code_range` states. Exact. -/
@[rust_type "http::status::StatusCode"]
structure http.status.StatusCode : Type where
  /-- The code (`as_u16()`). -/
  code : Std.U16
  /-- `100 ≤ code ≤ 999`. -/
  code_range : 100 ≤ code.val ∧ code.val ≤ 999

/-- The kinds of URI parsing error: the private `enum ErrorKind` of `http::uri`
(`http-1.6.0/src/uri/mod.rs` lines 128–142), constructor for constructor, with the Rust variant
names. Exact. -/
inductive ExtModel.UriErrorKind : Type where
  /-- `ErrorKind::InvalidUriChar`. -/
  | InvalidUriChar
  /-- `ErrorKind::InvalidScheme`. -/
  | InvalidScheme
  /-- `ErrorKind::InvalidAuthority`. -/
  | InvalidAuthority
  /-- `ErrorKind::InvalidPort`. -/
  | InvalidPort
  /-- `ErrorKind::InvalidFormat`. -/
  | InvalidFormat
  /-- `ErrorKind::SchemeMissing`. -/
  | SchemeMissing
  /-- `ErrorKind::AuthorityMissing`. -/
  | AuthorityMissing
  /-- `ErrorKind::PathAndQueryMissing`. -/
  | PathAndQueryMissing
  /-- `ErrorKind::PathDoesNotStartWithSlash`. -/
  | PathDoesNotStartWithSlash
  /-- `ErrorKind::TooLong`. -/
  | TooLong
  /-- `ErrorKind::Empty`. -/
  | Empty
  /-- `ErrorKind::SchemeTooLong`. -/
  | SchemeTooLong

/-- [http::uri::InvalidUri]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/mod.rs', lines 122:0-122:21

**Model: the one field of the Rust struct** `pub struct InvalidUri(ErrorKind)` (`uri/mod.rs`
line 122), the error kind (`ExtModel.UriErrorKind`). Exact; which kind a parse returns is computed
by `ExtModel.authorityTryFrom` for an authority (human decision HVD3) and part of the opaque
`ExtModel.uriTryFrom` for a URI (TRD3). -/
@[rust_type "http::uri::InvalidUri"]
structure http.uri.InvalidUri : Type where
  /-- The error kind (the tuple field `.0`). -/
  kind : ExtModel.UriErrorKind

/-- The carrier of `http.uri.Uri`: an opaque type together with the fact that it has an element
(`NonemptyType`; `Uri::default()` is `/`). Opaque, adds no axiom. -/
opaque ExtModel.UriCarrier : NonemptyType

/-- [http::uri::Uri]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/mod.rs', lines 96:0-96:14

**Model: an abstract type** (human decision TRD3). The Rust struct holds the parsed
scheme, authority and path (`pub struct Uri { scheme, authority, path_and_query }`, `uri/mod.rs`
lines 96–100). The targets read a `Uri` only through `Uri::scheme_str` and `Uri::authority`,
whose models (`Rmcp.FunsExternal`) are opaque functions of it, under the no-content rule. -/
@[rust_type "http::uri::Uri"]
def http.uri.Uri : Type := ExtModel.UriCarrier.type

/-- A `Uri` exists (the carrier's property). -/
instance http.uri.instNonemptyUri : Nonempty http.uri.Uri :=
  ExtModel.UriCarrier.property

/-- [http::uri::authority::Authority]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/authority.rs', lines 26:0-26:20

**Model: the one field of the Rust struct**, the authority's text (`pub struct Authority { data:
ByteStr }`, `uri/authority.rs` lines 26–28), as a Lean `String` whose UTF-8 encoding fits in an
Aeneas `Slice`. Exact (human decision HVD3 of 2026-12-17; before it an abstract type, TRD3): a
`ByteStr` is UTF-8 by its invariant, and the bound holds of every Rust `str`. Which texts
`Authority::try_from` accepts is `ExtModel.authorityTryFrom` (`Rmcp.FunsExternal`); the type itself
does not require an accepted text, so a statement about every `Authority` covers more than Rust
has. -/
@[rust_type "http::uri::authority::Authority"]
structure http.uri.authority.Authority : Type where
  /-- The text (the field `data`). -/
  text : String
  /-- The byte length fits in a slice. -/
  utf8ByteSize_le : text.utf8ByteSize ≤ Usize.max

/-- An `Authority` exists (the empty text; used for the type only). -/
instance http.uri.authority.instNonemptyAuthority : Nonempty http.uri.authority.Authority :=
  ⟨{ text := "", utf8ByteSize_le := by simp }⟩

/-- [http::error::Error]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/error.rs', lines 17:0-17:16

**Model: the error kind**, the private `enum ErrorKind` of `pub struct Error { inner: ErrorKind
}` (`error.rs` lines 17–33), constructor for constructor with the Rust variant names, the struct
and the enum flattened into one inductive. The payloads `InvalidStatusCode`, `InvalidMethod`,
`InvalidHeaderName`, `InvalidHeaderValue` and `MaxSizeReached` are structs with one private unit
field (one value each) and are left out; `InvalidUriParts` is the newtype of an `InvalidUri`
(`uri/mod.rs` line 126). Exact. The targets name two conversions: `From<!>`, which has no argument,
and, through `Builder::header` in HV01 (patch 27), `From<InvalidHeaderValue>`, whose model gives the
kind `HeaderValue`; no target reaches it with a value. -/
@[rust_type "http::error::Error"]
inductive http.error.Error : Type where
  /-- `ErrorKind::StatusCode(_)`. -/
  | StatusCode
  /-- `ErrorKind::Method(_)`. -/
  | Method
  /-- `ErrorKind::Uri(e)`. -/
  | Uri (e : http.uri.InvalidUri)
  /-- `ErrorKind::UriParts(InvalidUriParts(e))`. -/
  | UriParts (e : http.uri.InvalidUri)
  /-- `ErrorKind::HeaderName(_)`. -/
  | HeaderName
  /-- `ErrorKind::HeaderValue(_)`. -/
  | HeaderValue
  /-- `ErrorKind::MaxSizeReached(_)`. -/
  | MaxSizeReached

/-- The HTTP version: `pub struct Version(Http)` with the private `enum Http { Http09, Http10,
Http11, H2, H3, __NonExhaustive }` (`http-1.6.0/src/version.rs` lines 26 and 45–53), flattened
into one inductive, constructor for constructor. Exact. The default is `Http11` (lines 55–60). -/
inductive ExtModel.HttpVersion : Type where
  /-- `HTTP/0.9`. -/
  | Http09
  /-- `HTTP/1.0`. -/
  | Http10
  /-- `HTTP/1.1`. -/
  | Http11
  /-- `HTTP/2.0`. -/
  | H2
  /-- `HTTP/3.0`. -/
  | H3
  /-- The hidden variant `__NonExhaustive`, which `http` never builds. -/
  | NonExhaustive

/-- The carrier of the type-indexed map of `http::Extensions`: an opaque type together with the
fact that it has an element (`NonemptyType`). Opaque, adds no axiom. -/
opaque ExtModel.HttpAnyMapCarrier : NonemptyType

/-- The extensions of an HTTP message: `pub struct Extensions { map: Option<Box<AnyMap>> }` with
`AnyMap = HashMap<TypeId, Box<dyn AnyClone + Send + Sync>, BuildHasherDefault<IdHasher>>`
(`http-1.6.0/src/extensions.rs` lines 6 and 35–39), the map of trait objects over the abstract
`ExtModel.HttpAnyMapCarrier`. The default, the only value any model builds, is `map := none`
(`Extensions::new`, lines 44–46). -/
structure ExtModel.HttpExtensions : Type where
  /-- The boxed map, `none` while nothing was inserted. -/
  map : Option ExtModel.HttpAnyMapCarrier.type

/-- The head of an HTTP response: `pub struct Parts { status, version, headers, extensions,
_priv: () }` (`http-1.6.0/src/response.rs` lines 182–197), field for field. Exact. Its default
(`Parts::new`, lines 497–507) is `ExtModel.defaultResponseParts` (`Rmcp.FunsExternal`). -/
structure ExtModel.ResponseParts : Type where
  /-- The status (`status`). -/
  status : http.status.StatusCode
  /-- The HTTP version (`version`). -/
  version : ExtModel.HttpVersion
  /-- The headers (`headers`). -/
  headers : http.header.map.HeaderMap http.header.value.HeaderValue
  /-- The extensions (`extensions`). -/
  extensions : ExtModel.HttpExtensions

/-- [http::response::Builder]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/response.rs', lines 205:0-205:18

**Model: the one field of the Rust struct** `pub struct Builder { inner: Result<Parts> }`
(`response.rs` lines 205–207), the head built so far or the first error. Exact. -/
@[rust_type "http::response::Builder"]
structure http.response.Builder : Type where
  /-- The head built so far, or the first error (`inner`). -/
  inner : core.result.Result ExtModel.ResponseParts http.error.Error

/-- [http::response::Response]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/response.rs', lines 174:0-174:22

**Model: the two fields of the Rust struct** `pub struct Response<T> { head: Parts, body: T }`
(`response.rs` lines 174–177). The second field is named `bodyValue` because the generated name
of the method `Response::body` would be `http.response.Response.body`. Exact. -/
@[rust_type "http::response::Response"]
structure http.response.Response (T : Type) : Type where
  /-- The head (`head`). -/
  head : ExtModel.ResponseParts
  /-- The body (`body`). -/
  bodyValue : T

/-- The carrier of `http_body_util.combinators.box_body.BoxBody D E`: for each pair of types an
opaque type together with the fact that it has an element (`NonemptyType`). Opaque, adds no
axiom. -/
opaque ExtModel.BoxBodyCarrier : Type → Type → NonemptyType

/-- [http_body_util::combinators::box_body::BoxBody]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-body-util-0.1.5/src/combinators/box_body.rs', lines 12:0-12:24

**Model: an abstract type** (human decision TRD2: HTTP response bodies are opaque
values under the no-content rule). The Rust struct is a pinned trait object (`pub struct
BoxBody<D, E> { inner: Pin<Box<dyn Body<Data = D, Error = E> + Send + Sync + 'static>> }`,
`box_body.rs` lines 12–14), which Aeneas cannot translate, and the body is read only through
`http_body::Body::poll_frame`, whose receiver is `Pin<&mut Self>` (`http-body-1.1.0/src/lib.rs`
lines 62–65; `Pin` is an axiom type of the Aeneas library). The only models that build one are
the `prim` functions `static_text_body` and `text_body` of TR14 (the opaque `ExtModel.textBody`,
`Rmcp.FunsExternal`); no target reads one. The response head that carries the body is modelled
exactly (`ExtModel.ResponseParts`, with exact `StatusCode` constants; TRD2 as worded on
2026-12-09). -/
@[rust_type "http_body_util::combinators::box_body::BoxBody"]
def http_body_util.combinators.box_body.BoxBody (D : Type) (E : Type) : Type :=
  (ExtModel.BoxBodyCarrier D E).type

/-- A `BoxBody` exists (the carrier's property). -/
instance http_body_util.combinators.box_body.instNonemptyBoxBody (D E : Type) :
    Nonempty (http_body_util.combinators.box_body.BoxBody D E) :=
  (ExtModel.BoxBodyCarrier D E).property

/-! ## Types of the `ToolRouter` registration and visibility API (TRR01–TRR17, translation patch 25)

The targets of the ToolRouter cycle (human decisions TRRD1–TRRD4 of 2026-12-14, scope Medium) name
three types that are not translated. `ToolRoute` is an abstract type over an `opaque` carrier
(TRRD2: its field `call` is a trait object whose type reaches the async service layer; the only
field the targets read, `attr`, is read through the opaque projection `ExtModel.toolAttr` of
`Rmcp.FunsExternal`). The notifier `prim::Notifier` of patch 25 (hunk N1) is a ghost call counter
(TRRD3). `IntoValues` of `HashMap` (`merge` moves the other router's routes out with
`into_values`) is exact up to the order of the `HashMap` model. -/

/-- The carrier of `handler.server.router.tool.ToolRoute S`: for each type an opaque type together
with the fact that it has an element (`NonemptyType`). Opaque, adds no axiom. -/
opaque ExtModel.ToolRouteCarrier : Type → NonemptyType

/-- [rmcp::handler::server::router::tool::ToolRoute]
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 209:0-213:1
    Visibility: public
    (lines of the patched copy; upstream `7caec76` lines 158–163)

**Model: an abstract type** (human decision TRRD2). The Rust struct is `#[non_exhaustive] pub
struct ToolRoute<S> { pub call: Arc<DynCallToolHandler<S>>, pub attr: crate::model::Tool }`
(`handler/server/router/tool.rs` lines 158–163 at `7caec76`). `DynCallToolHandler<S>` is a `dyn
Fn(ToolCallContext<'_, S>) -> MaybeBoxFuture<..>` whose types reach `RequestContext` and `Peer`,
which Charon rejects (generic associated types, coroutines), so the type is `opaque` in the Charon
settings (`crates/rmcp/Cargo.toml`). No target builds a route, calls `call` or clones a route; the
targets read only `attr` (`ToolRoute::name`, `add_route`, `list_all`, `get`), each through
`prim::tool_attr` (patch 25, hunk A), whose model is the opaque projection `ExtModel.toolAttr`
(`Rmcp.FunsExternal`; `Tool` is a translated type, which this module cannot name). So a statement
can speak of a route only through `ExtModel.toolAttr`, i.e. of the `Tool` it carries, and of
nothing else. The carrier depends on `S` as the Rust type does. -/
@[rust_type "rmcp::handler::server::router::tool::ToolRoute"]
def handler.server.router.tool.ToolRoute (S : Type) : Type := (ExtModel.ToolRouteCarrier S).type

/-- A `ToolRoute` exists (the carrier's property). -/
instance handler.server.router.tool.instNonemptyToolRoute (S : Type) :
    Nonempty (handler.server.router.tool.ToolRoute S) :=
  (ExtModel.ToolRouteCarrier S).property

/-- [rmcp::handler::server::router::tool::prim::Notifier]
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 167:4-167:71
    (the module `prim` added by patch 25, hunk N1; lines of the patched copy)

**Model: a ghost call counter** (human decision TRRD3). The Rust newtype
`#[derive(Clone)] pub(super) struct Notifier(std::sync::Arc<dyn Fn() + Send + Sync>)` of patch 25
holds the callback that `set_notifier` installs (upstream the field
`notifier: Option<Arc<dyn Fn() + Send + Sync>>` of `ToolRouter`, line 333; Aeneas rejects the trait
object). Its field is private to the module `prim`, whose function `prim::notify` is the only caller
of the callback (`(notifier.0)()`, the upstream call `notifier()` of `notify_if_visible`, line 556).
`calls` is the number of calls of `prim::notify` on this value since `prim::notifier` built it, a
ghost quantity that the Rust value does not store. Review rule (from TRRD3; TRRD5, TRRD8): a
statement may compare `calls` before and after one operation (the number of notifier calls that
operation makes, e.g. `calls` of the result is `calls` of the argument plus one, or unchanged) and
may say whether the field `notifier` of a `ToolRouter` is `none`; it may not state the absolute
value of `calls` as a fact about the Rust value, except that `set_notifier` installs a notifier with
`calls = 0`, a fact about the model (no call since the callback was installed), not a value the Rust
router stores (TRRD5, TRRD8), and says nothing about what the callback does (in the SDK:
`bind_peer_notifier` and `Router::new` install callbacks that spawn a task sending
`notifications/tools/list_changed`). The model keeps no callback: every notifier that `set_notifier`
installs is `{ calls := 0 }`. A statement may not conclude that two notifiers created by different
`set_notifier` calls (`prim::notifier`), or two `ToolRouter` values holding such notifiers, are
equal or different (e.g. `set_notifier r f = set_notifier r g`), nor relate the `calls` of two
different notifiers (e.g. of a router and its clone). Nor may a statement conclude that two values
differ only because their `calls` differ (e.g. the result of `notify_if_visible` and its argument:
upstream `notify_if_visible` takes `&self`, lines 552–558). It may state that an operation leaves
the field `notifier` of its argument unchanged, that it adds one to its `calls` (the Rust field
keeps the same `Arc`), and that `set_notifier` installs a notifier with `calls = 0`. The rule
governs what a stated theorem concludes (in `Specs/` and `Proofs/`, corollaries and internal lemmas
included), not what is derivable: the forbidden equation follows in one step from the permitted
statement of `set_notifier` and still may not be stated. (Human decisions TRRD5, TRRD8.) A clone of
a `ToolRouter` (upstream lines 361–370) copies the counter, while the Rust clone shares the callback
(the `Arc`, line 333): the counts of a router and of its clone are separate in the model and both
include the calls made before the clone, so they are not the calls of the one Rust callback (no
statement relates them, TRRD5); no target clones a router. -/
@[rust_type "rmcp::handler::server::router::tool::prim::Notifier"]
structure handler.server.router.tool.prim.Notifier : Type where
  /-- The number of calls of `prim::notify` on this value (ghost). -/
  calls : Nat

/-- [std::collections::hash::map::IntoValues]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1926:0-1930:1
    Name pattern: [std::collections::hash::map::IntoValues]
    Visibility: public

**Model: the values not yet yielded, and the allocator.** The Rust struct is `IntoValues { inner:
IntoIter<K, V, A> }` (lines 1926–1932), the owning iterator of the table with the keys dropped
(`next` is `self.inner.next().map(|(_, v)| v)`, lines 2383–2385). `values` lists the values in the
order of the entries of the `HashMap` model, which carries no meaning (Rust's order follows the hash
table and is unspecified; the review rule of `std.collections.hash.map.HashMap`). -/
@[rust_type "std::collections::hash::map::IntoValues"]
structure std.collections.hash.map.IntoValues (K : Type) (V : Type) (A : Type) : Type where
  /-- The allocator of the table. -/
  alloc : A
  /-- The values still to be yielded. -/
  values : List V

/-! ## Types of the `PromptRouter` registration API (PRR01–PRR12, translation patch 26)

`PromptRoute` is an abstract type over an `opaque` carrier (human decision PRRD2 of 2026-12-15,
accepted finally on 2026-12-16, PRRD5; as `ToolRoute`, TRRD2): its field `get` is a trait object
whose type reaches the async service layer; the only field the targets read, `attr`, is read
through the opaque projection `ExtModel.promptAttr` of `Rmcp.FunsExternal`. -/

/-- The carrier of `handler.server.router.prompt.PromptRoute S`: for each type an opaque type
together with the fact that it has an element (`NonemptyType`). Opaque, adds no axiom. -/
opaque ExtModel.PromptRouteCarrier : Type → NonemptyType

/-- [rmcp::handler::server::router::prompt::PromptRoute]
    Source: 'crates/rmcp/src/handler/server/router/prompt.rs', lines 28:0-32:1
    Visibility: public
    (lines of the patched copy; upstream `7caec76` lines 9–14)

**Model: an abstract type** (human decision PRRD2; as `ToolRoute`, human decision TRRD2). The Rust
struct is `#[non_exhaustive] pub struct PromptRoute<S> { pub get: Arc<DynGetPromptHandler<S>>, pub
attr: crate::model::Prompt }` (`handler/server/router/prompt.rs` lines 9–14 at `7caec76`).
`DynGetPromptHandler<S>` is a `dyn Fn(PromptContext<'_, S>) -> MaybeBoxFuture<..>` whose types
reach `RequestContext` and `Peer`, which Charon rejects (generic associated types, coroutines), so
the type is `opaque` in the Charon settings (`formal/trusted/issues/aeneas-prompt-router.md`, Issue
3). No target builds a route, calls `get` or clones a route; they read only `attr`
(`PromptRoute::name`, `add_route`, `list_all`), each through `prim::prompt_attr` or
`prim::all_prompts` (patch 26), whose models use the opaque projection `ExtModel.promptAttr`; the
ORIGINAL targets `new`, `Default::default`, `remove_route`, `has_route` and the identity
`IntoPromptRoute` only move routes or the map. The carrier depends on `S` as the Rust type does.
Exact as a type: every Rust value is some element of the carrier; nothing else of the struct is
modelled. -/
@[rust_type "rmcp::handler::server::router::prompt::PromptRoute"]
def handler.server.router.prompt.PromptRoute (S : Type) : Type :=
  (ExtModel.PromptRouteCarrier S).type

/-- A `PromptRoute` exists (the carrier's property). -/
instance handler.server.router.prompt.instNonemptyPromptRoute (S : Type) :
    Nonempty (handler.server.router.prompt.PromptRoute S) :=
  (ExtModel.PromptRouteCarrier S).property

/-! ## Types of the HTTP `Host` and `Origin` checks (HV01–HV11, translation patch 27)

Two abstract types over `opaque` carriers (human decision HVD2 of 2026-12-17, signed off
by HVD6): `CancellationToken` of `tokio-util` and the newtype `prim::SharedSessionStore` that patch
27, hunk D, puts in the field `session_store` of `StreamableHttpServerConfig`. -/

/-- The carrier of `CancellationToken`: an opaque type together with the fact that it has an element
(`NonemptyType`). Opaque, adds no axiom. -/
opaque ExtModel.CancellationTokenCarrier : NonemptyType

/-- [tokio_util::sync::cancellation_token::CancellationToken]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/tokio-util-0.7.20/src/sync/cancellation_token.rs', lines 57:0-57:28
    Name pattern: [tokio_util::sync::cancellation_token::CancellationToken]
    Visibility: public

**Model: an abstract type** (human decision HVD2). The Rust struct is `pub struct CancellationToken
{ inner: Arc<tree_node::TreeNode> }` (lines 57–59), a node shared by the clones of a token, with
interior mutability. The targets only store and move a token, the field `cancellation_token` of
`StreamableHttpServerConfig`; none clones, cancels or tests one. Exact as a type: every Rust value
is some element of the carrier; nothing else is modelled. -/
@[rust_type "tokio_util::sync::cancellation_token::CancellationToken"]
def tokio_util.sync.cancellation_token.CancellationToken : Type :=
  ExtModel.CancellationTokenCarrier.type

/-- A `CancellationToken` exists (the carrier's property). -/
instance tokio_util.sync.cancellation_token.instNonemptyCancellationToken :
    Nonempty tokio_util.sync.cancellation_token.CancellationToken :=
  ExtModel.CancellationTokenCarrier.property

/-- The carrier of `prim::SharedSessionStore`: an opaque type together with the fact that it has an
element (`NonemptyType`). Opaque, adds no axiom. -/
opaque ExtModel.SharedSessionStoreCarrier : NonemptyType

/-- [rmcp::transport::streamable_http_server::tower::prim::SharedSessionStore]
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 274:4-274:75
    Visibility: public
    (added to the module `prim` by patch 27, hunk D; lines of the patched copy)

**Model: an abstract type** (human decision HVD2). The Rust newtype `pub struct
SharedSessionStore(Arc<dyn SessionStore>)` holds the `Arc<dyn SessionStore>` that the unmodified
field `session_store : Option<Arc<dyn SessionStore>>` of `StreamableHttpServerConfig` holds; Charon
cannot extract the trait object's vtable (`formal/trusted/issues/aeneas-http-checks.md`, Issue 1).
The targets only move the option with its configuration, and HV06 sets it to `None`; none calls a
method of a store. Exact as a type: every Rust value is some element of the carrier; nothing else
is modelled. -/
def transport.streamable_http_server.tower.prim.SharedSessionStore : Type :=
  ExtModel.SharedSessionStoreCarrier.type

/-- A `SharedSessionStore` exists (the carrier's property). -/
instance transport.streamable_http_server.tower.prim.instNonemptySharedSessionStore :
    Nonempty transport.streamable_http_server.tower.prim.SharedSessionStore :=
  ExtModel.SharedSessionStoreCarrier.property
