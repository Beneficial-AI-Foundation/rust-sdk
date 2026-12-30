/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Proofs.Defs.TowerChecks

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Tower
open rmcp.transport.streamable_http_server.tower

/-- If the HTTP server enforces the check of origins (`enforce_origin_validation()`) and its list of
allowed origins is empty, this check (`validate_origin_header`) refuses every request that has an
`Origin` header, with the status 403. By default the list is empty and the check is off. That the
server uses the check for every request is not part of the claim. This is about a translated copy of
the SDK's code with some changes; that the copy behaves the same is tested, not proved. What holds
for every claim, such as what is assumed about other libraries, is listed in
`formal/SPEC/README.md`. -/
theorem Theorems.tower.validate_origin_header_spec_of_enforced_nil
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (config : StreamableHttpServerConfig) (v : http.header.value.HeaderValue)
    (h_flag : config.validate_empty_origin_allowlist = true)
    (h_nil : config.allowed_origins.val = [])
    (h_origin : firstHeaderValue headers (utf8Bytes "origin") = some v) :
    validate_origin_header headers config ⦃
      (result : core.result.Result Unit ErrorResponse) =>
      result = .Err (Rejection.response
        (if isHeaderText v then
          if (originValue? v.inner.data.val).isSome then .originNotAllowed else .originInvalid
        else .originEncoding)) ⦄ := sorry

/-- When the HTTP server compares the `Origin` header of a request with its list of allowed origins,
`AllowedPort::matches` decides about the port. An allowed origin with the port p matches exactly
when p is the port that was read from the `Origin` header or, if none was read, the default port of
its scheme (80 for exactly `http`, 443 for exactly `https`). The rules `Any` and `Unspecified` match
every port. An allowed origin that ends in `:*` gets the rule `Any`. One that is written without a
port gets `Unspecified`, a use that the SDK calls deprecated. So does, by finding H82 of this
project, one whose port is not a number from 0 to 65535: it matches every port too. The server
compares origins only if the list is not empty or `enforce_origin_validation()` is set; by default
the check is off. How the header and the list are read is not covered, and neither is the comparison
of scheme and host. This is about the SDK's own code, translated to Lean. What holds for every
claim, such as what is assumed about other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.tower.AllowedPort.matches
    (self : rmcp.transport.streamable_http_server.tower.AllowedPort) (scheme : Str)
    (port : Option U16) :
    rmcp.transport.streamable_http_server.tower.AllowedPort.matches self scheme port ⦃
      (result : Bool) =>
      match self with
      | .Any => result = true
      | .Unspecified => result = true
      | .Exact allowed =>
        (result = true ↔ (port <|> Defs.Tower.defaultPort scheme.val) = some allowed) ⦄ := sorry
