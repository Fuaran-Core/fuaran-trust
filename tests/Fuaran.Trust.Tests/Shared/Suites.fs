// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Diametrical Ltd

/// Shared test suite registry executed on both .NET (Expecto) and JavaScript (Fable / Node).
module Fuaran.Trust.Tests.Suites

open Fuaran.Trust.Tests.Check
open Fuaran.Trust.Tests.CorpusTests

let shared (host: CorpusHost) : (string * Case list) list = [
    "Corpus", CorpusTests.cases host
    "Unit", TrustUnitTests.cases
    "Proofs.Oracle", TrustDifferential.cases
]
