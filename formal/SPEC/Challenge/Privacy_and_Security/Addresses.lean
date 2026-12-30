/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Proofs.Defs.MetadataResolver

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open rmcp
open Defs.MetadataResolver
open rmcp.transport.auth.metadata_resolver (AddressClass MetadataAddressResolver)

/-- An IPv4 address that the address check of the SDK's OAuth client disallows stays disallowed when
it is written as an IPv6 address. Disallowed are the networks 10/8, 172.16/12, 192.168/16, 127/8,
169.254/16, 100.64/10, 198.18/15, 224/4 and 0/8 and the address 255.255.255.255. For each of their
addresses in IPv4-mapped, NAT64 (64:ff9b::/96), IPv4-compatible or 6to4 form,
`is_disallowed_metadata_ipv6` answers "disallowed" and does not panic. Other ways to write an IPv4
address inside an IPv6 address are not covered, and neither is the code that calls the check. This
is about the SDK's own code, translated to Lean. What holds for every claim, such as what is assumed
about other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.auth.AuthorizationManager.is_disallowed_metadata_ipv6_of_ipv4Disallowed
    (addr : core.net.ip_addr.Ipv6Addr) (w : Nat) (h_dis : Defs.Net.ipv4Disallowed w = true)
    (h_form :
      Defs.Net.ipv6Value addr.addrSegments.val = Defs.Net.ipv4Mapped.base + w ∨
      Defs.Net.ipv6Value addr.addrSegments.val = Defs.Net.nat64WellKnown.base + w ∨
      Defs.Net.ipv6Value addr.addrSegments.val = w ∨
      ∃ low < 2 ^ 80,
        Defs.Net.ipv6Value addr.addrSegments.val = Defs.Net.sixToFour.base + w * 2 ^ 80 + low) :
    rmcp.transport.auth.AuthorizationManager.is_disallowed_metadata_ipv6 addr
      ⦃ (result : Bool) => result = true ⦄ := sorry

/-- When the base URL has a host name (other than `localhost` and names that end in `.localhost`;
capital letters and dots at the end make no difference), the address rules that
`MetadataAddressResolver::new` makes from it allow another URL (`allows_url`) exactly when its host
is not an IP address, or is a public one. So loopback, private and blocked addresses are refused,
while a URL without a host counts as "not an IP address". The rules are those of clients made with
`AuthorizationManager::new`: `new_allowing_private_addresses` also lets private addresses through,
and a client made with `new_with_oauth_http_client` does not have these rules. Public is the code's
own class: every address outside its disallowed lists. That is not the same as globally routable.
For a host name, the addresses are filtered later; see `allAllowed_of_new_eq_ok`. Which host a URL
has is decided by the `url` library; its functions are assumed to return without panicking. This is
about a translated copy of the SDK's code with some changes; that the copy behaves the same is
tested, not proved. What holds for every claim, such as what is assumed about other libraries, is
listed in `formal/SPEC/README.md`. -/
theorem Theorems.metadata_resolver.MetadataAddressResolver.allows_url_iff_public_of_new_eq_ok
    (base_url : url.Url) (r : MetadataAddressResolver) (d : Str)
    (h_host : ExtModel.urlHost base_url = some (url.host.Host.Domain d))
    (h_name : isLocalhostName d.val = false)
    (h : rmcp.transport.auth.metadata_resolver.MetadataAddressResolver.new base_url = ok r)
    (target : url.Url) :
    rmcp.transport.auth.metadata_resolver.MetadataAddressResolver.allows_url r target
      ⦃ (result : Bool) =>
      (result = true ↔
        ∀ ip, literalIp (ExtModel.urlHost target) = some ip →
          addressClass ip = .Public) ⦄ := sorry

/-- The address rules that `MetadataAddressResolver::new` makes from a base URL also filter the
addresses found for a host name. `allowed_addresses` passes on only public addresses, and in
addition loopback ones if the host of the base URL is a loopback address or a `localhost` name, and
private ones if it is a private address. Blocked addresses are never passed on. The hosts of the
proxies set in the environment are exempt. `allowed_addresses` is the filter inside the SDK's
function `resolve`; the translated copy (patch 05) moves it into a function of its own. The rules
are those of clients made with `AuthorizationManager::new`: `new_allowing_private_addresses` also
lets private addresses through, and a client made with `new_with_oauth_http_client` does not have
these rules. What "public" and "`localhost` name" mean is explained at
`allows_url_iff_public_of_new_eq_ok`. That every connection goes through this filter is not part of
the claim. This is about a translated copy of the SDK's code with some changes; that the copy
behaves the same is tested, not proved. What holds for every claim, such as what is assumed about
other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.metadata_resolver.MetadataAddressResolver.allAllowed_of_new_eq_ok
    (base_url : url.Url) (r : MetadataAddressResolver)
    (h : rmcp.transport.auth.metadata_resolver.MetadataAddressResolver.new base_url = ok r)
    (host : String) (h_unfiltered : host ∉ r.unfiltered_hosts.data.val)
    (resolved v : alloc.vec.Vec core.net.socket_addr.SocketAddr)
    (h_res : rmcp.transport.auth.metadata_resolver.MetadataAddressResolver.allowed_addresses r host
      resolved = ok (some v)) :
    AllAllowed (baseClasses (ExtModel.urlHost base_url)) v.val := sorry
