/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Proofs.Defs.AuthMetadata

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.AuthMetadata Defs.MetadataResolver
open rmcp.transport.auth.metadata_resolver (AddressClass)

/-- The check of OAuth metadata URLs (`is_allowed_metadata_url`) refuses every URL whose host is
`metadata`, `metadata.google.internal` or `metadata.azure.internal`, names under which clouds offer
internal data to their machines. Capital letters and dots at the end make no difference, and neither
do the base URL and the setting that allows private addresses. Other names are not covered. Which
host a URL has is decided by the `url` library; its functions are assumed to return without
panicking, and the host name of the base URL is assumed to be valid UTF-8. This is about a
translated copy of the SDK's code with some changes; that the copy behaves the same is tested, not
proved. What holds for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.auth.AuthorizationManager.is_allowed_metadata_url_eq_false_of_isCloudMetadataName
    (base_url target : url.Url)
    (allow_private : Bool) (d : Str) (h_base : HostUtf8 base_url)
    (h_host : ExtModel.urlHost target = some (url.host.Host.Domain d))
    (hc : isCloudMetadataName d.val = true) :
    rmcp.transport.auth.AuthorizationManager.is_allowed_metadata_url base_url target allow_private
      ⦃ (result : Bool) =>
      result = false ⦄ := sorry

/-- The check of OAuth metadata URLs (`is_allowed_metadata_url`) refuses every URL whose host is an
IP address of the class Blocked, for every base URL and also when private addresses are allowed.
Blocked are the addresses on the code's disallowed lists that are neither loopback nor private, such
as the link-local ones (169.254/16 and fe80::/10) and multicast. Which host a URL has is decided by
the `url` library; its functions are assumed to return without panicking, and the host name of the
base URL is assumed to be valid UTF-8. This is about a translated copy of the SDK's code with some
changes; that the copy behaves the same is tested, not proved. What holds for every claim, such as
what is assumed about other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.auth.AuthorizationManager.is_allowed_metadata_url_eq_false_of_addressClass_eq_blocked
    (base_url target : url.Url)
    (allow_private : Bool) (h : url.host.Host Str) (h_base : HostUtf8 base_url)
    (h_host : ExtModel.urlHost target = some h)
    (h_blocked : (hostIp h).map addressClass = some AddressClass.Blocked) :
    rmcp.transport.auth.AuthorizationManager.is_allowed_metadata_url base_url target allow_private
      ⦃ (result : Bool) =>
      result = false ⦄ := sorry

/-- A server can tell the OAuth client where its metadata is. The function that reads this,
`resolve_resource_metadata_url`, returns only a URL with the same origin as the base URL (scheme,
host and port), or one that meets the rules of the check `is_allowed_metadata_url` with the same
setting for private addresses. Which texts are URLs, and what their parts are, is decided by the
`url` library; nothing is claimed for a call in which it panics. This is about a translated copy of
the SDK's code with some changes; that the copy behaves the same is tested, not proved. What holds
for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.auth.AuthorizationManager.isSameOrigin_or_isAllowedMetadataUrl_of_resolve_resource_metadata_url_eq_ok_some
    (value : Str) (base_url : url.Url) (allow_private : Bool) (u : url.Url)
    (h : rmcp.transport.auth.AuthorizationManager.resolve_resource_metadata_url value base_url
      allow_private = ok (some u)) :
    isSameOrigin base_url u = true ∨ isAllowedMetadataUrl base_url u allow_private = true := sorry

/-- If the base URL uses https, every URL that the OAuth client's function
`resolve_resource_metadata_url` returns uses https too. So the place that a server names for its
metadata cannot lead from https to http here. Which texts are URLs, and what their parts are, is
decided by the `url` library; nothing is claimed for a call in which it panics. This is about a
translated copy of the SDK's code with some changes; that the copy behaves the same is tested, not
proved. What holds for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.auth.AuthorizationManager.urlScheme_eq_https_of_resolve_resource_metadata_url_eq_ok_some
    (value : Str)
    (base_url : url.Url) (allow_private : Bool) (u : url.Url)
    (h_https : (ExtModel.urlScheme base_url).val = utf8Bytes "https")
    (h : rmcp.transport.auth.AuthorizationManager.resolve_resource_metadata_url value base_url
      allow_private = ok (some u)) :
    (ExtModel.urlScheme u).val = utf8Bytes "https" := sorry
