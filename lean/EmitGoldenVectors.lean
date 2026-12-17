import ChopCert

/-!
# EmitGoldenVectors.lean

Executable Pure-`Init` Lean `4.37.0` oracle that evaluates the certified
`ChopCert` checkers on 18 golden vectors covering `CH1`–`CH5`, `BUG1`–`BUG5`,
live Hippo SQLite trigger schemas (`chunks_ai/ad/au` FTS5 sync and
`evidence_records_no_update/no_delete` `RAISE(ABORT)` immutability), and
adversarial cases (`ATK-01..ATK-11`), emitting canonical LF-normalized
`../artifacts/golden_vectors.json` and its FIPS 180-4 SHA-256 sidecar
`../artifacts/golden_vectors.json.sha256`.
-/

namespace EmitGolden

open ChopCert

-- ============================================================================
-- 1. Pure-Init FIPS 180-4 SHA-256 over ByteArray
-- ============================================================================

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padSha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut out := msg.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0x00
  for i in [:8] do
    let shift : UInt64 := (7 - i).toUInt64 * 8
    out := out.push ((bitLen >>> shift) &&& 0xFF).toUInt8
  return out

private def sha256Hex (s : String) : String := Id.run do
  let padded := padSha256 s.toUTF8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for b in [:numBlocks] do
    let base := b * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      let off := base + i * 4
      let b0 := (padded.get! off).toUInt32
      let b1 := (padded.get! (off + 1)).toUInt32
      let b2 := (padded.get! (off + 2)).toUInt32
      let b3 := (padded.get! (off + 3)).toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut bb := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& bb) ^^^ (a &&& c) ^^^ (bb &&& c)
      let temp2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := bb
      bb := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + bb
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  let words : Array UInt32 := #[h0, h1, h2, h3, h4, h5, h6, h7]
  let hexDigits : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let mut chars : List Char := []
  for word in words do
    for shift in [0, 4, 8, 12, 16, 20, 24, 28] do
      let nib := ((word >>> (28 - shift).toUInt32) &&& 0xF).toNat
      chars := hexDigits[nib]! :: chars
  return String.ofList chars.reverse

-- ============================================================================
-- 2. JSON Formatting Helpers (Canonical Deterministic LF Formatting)
-- ============================================================================

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def timingStr : Timing → String
  | Timing.before => "before"
  | Timing.after => "after"

private def eventStr : DmlEvent → String
  | DmlEvent.insert => "insert"
  | DmlEvent.update => "update"
  | DmlEvent.delete => "delete"

private def moverStr : MoverClass → String
  | MoverClass.both => "both"
  | MoverClass.right => "right"
  | MoverClass.left => "left"
  | MoverClass.nonMover => "non_mover"

private def jsonPiece (p : TxPiece) : String :=
  "{" ++
  "\"id\": " ++ toString p.id ++ ", " ++
  "\"tx_id\": " ++ toString p.txId ++ ", " ++
  "\"piece_idx\": " ++ toString p.pieceIdx ++ ", " ++
  "\"read_mask\": " ++ toString (maskOf p.readSet) ++ ", " ++
  "\"write_mask\": " ++ toString (maskOf p.writeSet) ++ ", " ++
  "\"may_abort\": " ++ jsonBool p.mayAbort ++ ", " ++
  "\"mover\": " ++ jsonStr (moverStr p.mover) ++
  "}"

private def jsonTrigger (t : TriggerRule) : String :=
  "{" ++
  "\"id\": " ++ toString t.id ++ ", " ++
  "\"timing\": " ++ jsonStr (timingStr t.timing) ++ ", " ++
  "\"event\": " ++ jsonStr (eventStr t.event) ++ ", " ++
  "\"src_table\": " ++ toString t.srcTable ++ ", " ++
  "\"read_mask\": " ++ toString (maskOf t.readSet) ++ ", " ++
  "\"write_mask\": " ++ toString (maskOf t.writeSet) ++ ", " ++
  "\"may_abort\": " ++ jsonBool t.mayAbort ++
  "}"

private def jsonExpandedPiece (p : TxPiece) : String :=
  "{" ++
  "\"id\": " ++ toString p.id ++ ", " ++
  "\"read_mask\": " ++ toString (maskOf p.readSet) ++ ", " ++
  "\"write_mask\": " ++ toString (maskOf p.writeSet) ++ ", " ++
  "\"may_abort\": " ++ jsonBool p.mayAbort ++
  "}"

/-- Exact executable check for trigger-cascade DAG acyclicity via Kahn's algorithm. -/
private def isTriggerDAGAcyclic (triggers : List TriggerRule) : Bool := Id.run do
  let edges := triggerCascadeEdges triggers
  let ids := triggers.map (fun t => t.id)
  let mut active := ids
  let mut changed := true
  while changed do
    changed := false
    let mut nextActive : List Nat := []
    for u in active do
      let hasOut := edges.any (fun e => e.1 == u && active.contains e.2)
      if hasOut then
        nextActive := u :: nextActive
      else
        changed := true
    active := nextActive
  return active.isEmpty

private def emitSCGraphVector (vid category law desc : String) (g : SCGraph) : String :=
  let expPieces := expandWorkload g
  let naiveCyc := hasSCCycleBool g.pieces
  let expCyc := hasExpandedSCCycleBool g
  let rbSafe := isExpandedRollbackSafeBool g
  let dagOk := isTriggerDAGAcyclic g.triggers
  let certOk := (!expCyc) && rbSafe && dagOk
  "    {\n" ++
  "      \"id\": " ++ jsonStr vid ++ ",\n" ++
  "      \"category\": " ++ jsonStr category ++ ",\n" ++
  "      \"law\": " ++ jsonStr law ++ ",\n" ++
  "      \"description\": " ++ jsonStr desc ++ ",\n" ++
  "      \"pieces\": [" ++ String.intercalate ", " (g.pieces.map jsonPiece) ++ "],\n" ++
  "      \"triggers\": [" ++ String.intercalate ", " (g.triggers.map jsonTrigger) ++ "],\n" ++
  "      \"expected\": {\n" ++
  "        \"naive_sc_cycle\": " ++ jsonBool naiveCyc ++ ",\n" ++
  "        \"expanded_sc_cycle\": " ++ jsonBool expCyc ++ ",\n" ++
  "        \"rollback_safe\": " ++ jsonBool rbSafe ++ ",\n" ++
  "        \"trigger_dag_acyclic\": " ++ jsonBool dagOk ++ ",\n" ++
  "        \"overall_certified\": " ++ jsonBool certOk ++ ",\n" ++
  "        \"expanded_pieces\": [" ++ String.intercalate ", " (expPieces.map jsonExpandedPiece) ++ "]\n" ++
  "      }\n" ++
  "    }"

private def jsonAtom (a : Atom) : String :=
  "{\"rel\": " ++ toString a.rel ++ ", \"args\": " ++ jsonNatList a.args ++ "}"

private def jsonCQ (q : CQ) : String :=
  "{\"head_vars\": " ++ jsonNatList q.headVars ++ ", \"body\": [" ++
  String.intercalate ", " (q.body.map jsonAtom) ++ "]}"

private def jsonDep (d : InclusionDep) : String :=
  "{\"lhs_rel\": " ++ toString d.lhsRel ++ ", \"rhs_rel\": " ++ toString d.rhsRel ++
  ", \"col_map\": " ++ jsonNatList d.colMap ++ "}"

private def emitContainmentVector (vid category law desc : String)
    (q1 q2 : CQ) (sigma : List InclusionDep) (steps : Nat) (h : Nat → Nat) : String :=
  let contained := checkSelfishHomBool q1 q2 sigma steps h
  let chased := selfishChase q1 sigma steps
  "    {\n" ++
  "      \"id\": " ++ jsonStr vid ++ ",\n" ++
  "      \"category\": " ++ jsonStr category ++ ",\n" ++
  "      \"law\": " ++ jsonStr law ++ ",\n" ++
  "      \"description\": " ++ jsonStr desc ++ ",\n" ++
  "      \"q1\": " ++ jsonCQ q1 ++ ",\n" ++
  "      \"q2\": " ++ jsonCQ q2 ++ ",\n" ++
  "      \"sigma\": [" ++ String.intercalate ", " (sigma.map jsonDep) ++ "],\n" ++
  "      \"chase_steps\": " ++ toString steps ++ ",\n" ++
  "      \"expected\": {\n" ++
  "        \"contained\": " ++ jsonBool contained ++ ",\n" ++
  "        \"chase_facts\": [" ++ String.intercalate ", " (chased.facts.map jsonAtom) ++ "]\n" ++
  "      }\n" ++
  "    }"

private def emitMoverVector (vid category law desc : String)
    (a b : FootprintAction) (probeAddr : Nat) : String :=
  let disj := FootprintsDisjoint a b
  let valAB := execTrace [a, b] zeroStore probeAddr
  let valBA := execTrace [b, a] zeroStore probeAddr
  let comm := (valAB == valBA) && disj
  "    {\n" ++
  "      \"id\": " ++ jsonStr vid ++ ",\n" ++
  "      \"category\": " ++ jsonStr category ++ ",\n" ++
  "      \"law\": " ++ jsonStr law ++ ",\n" ++
  "      \"description\": " ++ jsonStr desc ++ ",\n" ++
  "      \"actions\": [\n" ++
  "        {\"tid\": " ++ toString a.tid ++ ", \"read_mask\": " ++ toString (maskOf a.readSet) ++
    ", \"write_mask\": " ++ toString (maskOf a.writeSet) ++ ", \"mover\": " ++ jsonStr (moverStr a.mover) ++ "},\n" ++
  "        {\"tid\": " ++ toString b.tid ++ ", \"read_mask\": " ++ toString (maskOf b.readSet) ++
    ", \"write_mask\": " ++ toString (maskOf b.writeSet) ++ ", \"mover\": " ++ jsonStr (moverStr b.mover) ++ "}\n" ++
  "      ],\n" ++
  "      \"probe_addr\": " ++ toString probeAddr ++ ",\n" ++
  "      \"expected\": {\n" ++
  "        \"footprints_disjoint\": " ++ jsonBool disj ++ ",\n" ++
  "        \"commutes\": " ++ jsonBool comm ++ ",\n" ++
  "        \"val_order_ab\": " ++ toString valAB ++ ",\n" ++
  "        \"val_order_ba\": " ++ toString valBA ++ "\n" ++
  "      }\n" ++
  "    }"

-- ============================================================================
-- 3. Additional Golden Workloads (Coalesced, Hippo Schemas, DAG, Movers)
-- ============================================================================

private def bug1CoalescedWorkload : SCGraph :=
  { pieces :=
      [ coalescePieces
          { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
            mayAbort := false, mover := MoverClass.nonMover }
          { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
            mayAbort := false, mover := MoverClass.nonMover }
      , coalescePieces
          { id := 2, txId := 1, pieceIdx := 0, readSet := resOf 1, writeSet := resOf 3,
            mayAbort := false, mover := MoverClass.nonMover }
          { id := 3, txId := 1, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
            mayAbort := false, mover := MoverClass.nonMover }
      ]
    triggers := bug1Workload.triggers }

private def bug2HoistedWorkload : SCGraph :=
  { pieces :=
      [ { id := 2, txId := 0, pieceIdx := 0, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 0, txId := 0, pieceIdx := 1, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 2, readSet := resOf 1, writeSet := resOf 1,
          mayAbort := false, mover := MoverClass.nonMover }
      ]
    triggers := bug2LateRaiseAbortWorkload.triggers }

private def bug3MutualTriggerWorkload : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover } ]
    triggers :=
      [ { id := 0, timing := Timing.after, event := DmlEvent.update,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 1, mayAbort := false }
      , { id := 1, timing := Timing.after, event := DmlEvent.update,
          srcTable := 1, readSet := resOf 1, writeSet := resOf 0, mayAbort := false }
      ] }

private def atk06SelfTriggerWorkload : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover } ]
    triggers :=
      [ { id := 0, timing := Timing.after, event := DmlEvent.update,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 0, mayAbort := false } ] }

private def valid3StageDagWorkload : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 1, pieceIdx := 0, readSet := resOf 4, writeSet := resOf 4,
          mayAbort := false, mover := MoverClass.both }
      ]
    triggers :=
      [ { id := 0, timing := Timing.after, event := DmlEvent.insert,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 1, mayAbort := false }
      , { id := 1, timing := Timing.after, event := DmlEvent.insert,
          srcTable := 1, readSet := resOf 1, writeSet := resOf 2, mayAbort := false }
      , { id := 2, timing := Timing.after, event := DmlEvent.insert,
          srcTable := 2, readSet := resOf 2, writeSet := resOf 3, mayAbort := false }
      ] }

/-- Live Hippo FTS5 schema: `chunks` (tbl 0), `chunks_fts` (tbl 1), `docs` (tbl 2),
    with `chunks_ai` (`AFTER INSERT ON chunks -> write chunks_fts`). -/
private def hippoFts5CycleUnsafe : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 2, txId := 1, pieceIdx := 0, readSet := resOf 1, writeSet := resOf 1,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 3, txId := 1, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      ]
    triggers :=
      [ { id := 0, timing := Timing.after, event := DmlEvent.insert,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 1, mayAbort := false } ] }

/-- Live Hippo `discovery-memory.sqlite` safe chopped plan:
    `evidence_records` (tbl 3) immutability guard hoisted to piece 0,
    `chunks` (tbl 0) -> `chunks_fts` (tbl 1) acyclic with disjoint reader on `meta` (tbl 4). -/
private def hippoDiscoverySafeHoisted : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 3, writeSet := resOf 3,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.right }
      , { id := 2, txId := 1, pieceIdx := 0, readSet := resOf 4, writeSet := resOf 4,
          mayAbort := false, mover := MoverClass.both }
      ]
    triggers :=
      [ { id := 0, timing := Timing.before, event := DmlEvent.update,
          srcTable := 3, readSet := resOf 3, writeSet := [], mayAbort := true }
      , { id := 1, timing := Timing.after, event := DmlEvent.insert,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 1, mayAbort := false }
      ] }

/-- ATK-11: BEFORE trigger on tbl 0 reads/normalizes tbl 4 while AFTER trigger writes tbl 5,
    closing a hidden SC-cycle with concurrent transaction T1 touching tbl 4 and tbl 2. -/
private def atk11BeforeAfterInversion : SCGraph :=
  { pieces :=
      [ { id := 0, txId := 0, pieceIdx := 0, readSet := resOf 0, writeSet := resOf 0,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 1, txId := 0, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 2, txId := 1, pieceIdx := 0, readSet := resOf 4, writeSet := resOf 4,
          mayAbort := false, mover := MoverClass.nonMover }
      , { id := 3, txId := 1, pieceIdx := 1, readSet := resOf 2, writeSet := resOf 2,
          mayAbort := false, mover := MoverClass.nonMover }
      ]
    triggers :=
      [ { id := 0, timing := Timing.before, event := DmlEvent.insert,
          srcTable := 0, readSet := resOf 4, writeSet := [], mayAbort := false }
      , { id := 1, timing := Timing.after, event := DmlEvent.insert,
          srcTable := 0, readSet := resOf 0, writeSet := resOf 5, mayAbort := false }
      ] }

private def actDisjointRight : FootprintAction :=
  { tid := 0
    readSet := resOf 0
    writeSet := resOf 1
    mover := MoverClass.right
    step := fun s => storeSet s 1 (s 0 + 5)
    writesOnly := by
      intro s addr hnw
      rw [hasRes_singleton] at hnw
      have hne : eqBool addr 1 = false := (eqBool_false addr 1).mpr (of_decide_eq_false hnw)
      simp [storeSet, hne]
    readsOnly := by
      intro s1 s2 hread addr hwr
      rw [hasRes_singleton] at hwr
      have h1 : addr = 1 := of_decide_eq_true hwr
      subst h1
      simp only [storeSet, eqBool, ↓reduceIte]
      rw [hread 0 (by decide)] }

private def actDisjointOther : FootprintAction :=
  { tid := 1
    readSet := resOf 2
    writeSet := resOf 3
    mover := MoverClass.left
    step := fun s => storeSet s 3 (s 2 + 7)
    writesOnly := by
      intro s addr hnw
      rw [hasRes_singleton] at hnw
      have hne : eqBool addr 3 = false := (eqBool_false addr 3).mpr (of_decide_eq_false hnw)
      simp [storeSet, hne]
    readsOnly := by
      intro s1 s2 hread addr hwr
      rw [hasRes_singleton] at hwr
      have h3 : addr = 3 := of_decide_eq_true hwr
      subst h3
      simp only [storeSet, eqBool, ↓reduceIte]
      rw [hread 2 (by decide)] }

private def buildJson : String :=
  let vectors : List String :=
    [ emitSCGraphVector "gv_01_valid_finechop" "ch1_sc_graph" "CH1"
        "Constructive valid finechop with 1 AFTER INSERT trigger and piece-0 abort"
        sampleValidFinechop
    , emitSCGraphVector "gv_02_bug1_hidden_trigger_cycle" "ch1_sc_graph" "CH1"
        "BUG1/ATK-01: hidden AFTER INSERT trigger closes 4-cycle missed by naive chopper"
        bug1Workload
    , emitSCGraphVector "gv_03_bug1_coalesced_safe" "ch1_sc_graph" "CH1"
        "CH1 minimal coalescing of Tx0 restores trigger-expanded SC-acyclicity"
        bug1CoalescedWorkload
    , emitSCGraphVector "gv_04_atk02_3tx_trigger_cycle" "ch1_sc_graph" "CH1"
        "ATK-02: transitive 3-transaction trigger conflict cycle T0->T1->T2->T0"
        bug1ThreeTxWorkload
    , emitSCGraphVector "gv_05_bug2_late_raise_abort" "ch2_rollback" "CH2"
        "BUG2/ATK-03: BEFORE UPDATE RAISE(ABORT) trigger in piece 2 leaks committed prefix"
        bug2LateRaiseAbortWorkload
    , emitSCGraphVector "gv_06_bug2_hoisted_piece0_safe" "ch2_rollback" "CH2"
        "CH2 hoisting abort-capable trigger piece to pieceIdx 0 restores atomicity"
        bug2HoistedWorkload
    , emitSCGraphVector "gv_07_atk04_late_fk_abort" "ch2_rollback" "CH2"
        "ATK-04: deferred FK/UNIQUE abort in piece 1 violates Rollback-First-Piece law"
        bug2LateFkAbortWorkload
    , emitSCGraphVector "gv_08_bug3_mutual_trigger_cycle" "ch3_trigger_dag" "CH3"
        "BUG3/ATK-05: mutual trigger cascade cycle 0->1->0 fails strict rank termination"
        bug3MutualTriggerWorkload
    , emitSCGraphVector "gv_09_atk06_self_trigger_loop" "ch3_trigger_dag" "CH3"
        "ATK-06: self-triggering AFTER UPDATE loop 0->0 rejected by trigger DAG gate"
        atk06SelfTriggerWorkload
    , emitSCGraphVector "gv_10_valid_3stage_trigger_dag" "ch3_trigger_dag" "CH3"
        "CH3 valid 3-stage acyclic trigger cascade 0->1->2->3 with strict rank"
        valid3StageDagWorkload
    , emitSCGraphVector "gv_11_hippo_fts5_chunks_cycle_unsafe" "hippo_schema" "CH1"
        "Live Hippo FTS5 chunks_ai trigger closes hidden SC-cycle with concurrent FTS reader"
        hippoFts5CycleUnsafe
    , emitSCGraphVector "gv_12_hippo_discovery_immutability_hoisted" "hippo_schema" "CH2"
        "Live Hippo discovery-memory evidence_records_no_update hoisted to piece 0 + chunks_ai"
        hippoDiscoverySafeHoisted
    , emitContainmentVector "gv_13_ch4_selfish_contained_with_dep" "ch4_selfish_containment" "CH4"
        "CH4 positive containment Q1 <=_Sigma Q2 under inclusion dependency S(y)->T(y)"
        cqBug4Q1 cqBug4Q2 [depSImpliesT] 1 id
    , emitContainmentVector "gv_14_bug4_selfish_countermodel" "ch4_selfish_containment" "CH4"
        "BUG4/ATK-07/ATK-08: dropped S->T inclusion yields minimal selfish countermodel"
        cqBug4Q1 cqBug4Q2 [] 1 id
    , emitContainmentVector "gv_15_bug4_predicate_mismatch" "ch4_selfish_containment" "CH4"
        "BUG4 predicate mismatch R(x,y) vs T(x,y) refuted by canonical selfish model"
        cqMismatchQ1 cqMismatchQ2 [] 1 id
    , emitMoverVector "gv_16_ch5_valid_disjoint_movers" "ch5_mover_irs" "CH5"
        "CH5 disjoint right/left mover actions commute identically on all addresses"
        actDisjointRight actDisjointOther 1
    , emitMoverVector "gv_17_bug5_nonmover_promotion" "ch5_mover_irs" "CH5"
        "BUG5/ATK-09: promoting read-x past write-x=99 diverges (y=1 vs y=100)"
        bug5ActReadXWriteY bug5ActWriteX99 1
    , emitMoverVector "gv_18_atk10_split_check_then_act" "ch5_mover_irs" "CH5"
        "ATK-10: split check-then-act version bump diverges (val=50 vs val=10)"
        actSplitCheckWrite actVersionBump 1
    , emitSCGraphVector "gv_19_atk11_before_after_inversion" "ch1_sc_graph" "CH1"
        "ATK-11: BEFORE trigger read dependency on tbl 4 creates hidden SC-cycle"
        atk11BeforeAfterInversion
    ]
  "{\n" ++
  "  \"schema_version\": \"chopcert.golden_vectors.v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString vectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" vectors ++ "\n" ++
  "  ]\n" ++
  "}\n"

end EmitGolden

def main : IO Unit := do
  let outDir : System.FilePath := ".." / "artifacts"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.json.sha256"
  let content := EmitGolden.buildJson
  let digest := EmitGolden.sha256Hex content
  IO.FS.writeFile jsonPath content
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println s!"Emitted {jsonPath} ({content.toUTF8.size} bytes), sha256={digest}"
