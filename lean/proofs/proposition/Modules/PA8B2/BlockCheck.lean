import PA8B2.LadderCheck

def ladCheckGe (v lo hi N W B : Nat) : Bool :=
  if ladSafeSlots v N W then
    let subMask := ladRangeMask lo hi W B
    let topMask := ladRangeMask lo hi W (2 ^ (W - 1))
    decide (((v - subMask) &&& topMask) == topMask)
  else
    false

def ladCheckLe (v lo hi N W B : Nat) : Bool :=
  if ladSafeSlots v N W then
    let subMask := ladRangeMask lo hi W (B + 1)
    let topMask := ladRangeMask lo hi W (2 ^ (W - 1))
    decide (((v - subMask) &&& topMask) == 0)
  else
    false

def ladBlockDivStep (v c d L W fuel : Nat) : Option (Nat × Nat) :=
  if ladSafeSlots v L W && ladSafeSlots c d W then
    match ladDivStepDoubling (v + c - ladRangeMask 0 d W (2 ^ (W - 1))) d L W fuel with
    | none => none
    | some v' => some (v', v' >>> ((L - d) * W))
  else
    none

def ladBlockDivSteps (v : Nat) (cs : List (Nat × Nat)) (L W fuel : Nat) : Option (Nat × List (Nat × Nat)) :=
  match cs with
  | [] => some (v, [])
  | (d, c) :: rest =>
    match ladBlockDivStep v c d L W fuel with
    | none => none
    | some (v', c') =>
      match ladBlockDivSteps v' rest L W fuel with
      | none => none
      | some (v'', rest') => some (v'', (d, c') :: rest')

def ladInitCarries (ds : List Nat) (W : Nat) : List (Nat × Nat) :=
  match ds with
  | [] => []
  | d :: rest => (d, ladRangeMask 0 d W (2 ^ (W - 1))) :: ladInitCarries rest W

def ladBlockInitDiff1 (m0 L W : Nat) : Nat :=
  let base := ladRangeMask 0 L W (2 ^ (W - 1))
  if m0 == 0 then base + 1 - (1 <<< W) else base

def ladBlockInitDiff2 (m0 L W : Nat) : Nat :=
  let base := ladRangeMask 0 L W (2 ^ (W - 1))
  if m0 == 0 then base + 1 - (2 <<< W) + (1 <<< (2 * W)) else base

def ladBlockInitDiff4 (m0 L W : Nat) : Nat :=
  let base := ladRangeMask 0 L W (2 ^ (W - 1))
  if m0 == 0 then
    base + 1 - (4 <<< W) + (6 <<< (2 * W)) - (4 <<< (3 * W)) + (1 <<< (4 * W))
  else base

def ladBlockInitDiff8 (m0 L W : Nat) : Nat :=
  let base := ladRangeMask 0 L W (2 ^ (W - 1))
  if m0 == 0 then ladInitC1 L W else base

def ladNegSumSmall (chunk count W bias acc : Nat) : Nat :=
  match count with
  | 0 => acc
  | n + 1 =>
    let x := chunk % (2 ^ W)
    let acc' := if x < bias then acc + (bias - x) else acc
    ladNegSumSmall (chunk >>> W) n W bias acc'

def ladNegSumFastGo (cur rem W bias acc : Nat) : Nat :=
  if rem == 0 then acc
  else if rem ≤ 64 then ladNegSumSmall cur rem W bias acc
  else
    let ch := cur % (2 ^ (64 * W))
    let a' := ladNegSumSmall ch 64 W bias acc
    ladNegSumFastGo (cur >>> (64 * W)) (rem - 64) W bias a'
termination_by rem

def ladNegSumFast (v count W acc : Nat) : Nat :=
  ladNegSumFastGo v count W (2 ^ (W - 1)) acc

def ladCheckTripleLoHi (v m0 L W P Lu U pos : Nat) : Nat → Bool
  | 0 => decide (L ≤ pos)
  | k + 1 =>
    if L ≤ pos then true
    else
      if (if (m0 + pos) / P ≤ Lu then
            ladCheckGe (v + ladRangeMask pos (if ((m0 + pos) / P + 1) * P - m0 < L then ((m0 + pos) / P + 1) * P - m0 else L) W (Lu - (m0 + pos) / P))
              pos (if ((m0 + pos) / P + 1) * P - m0 < L then ((m0 + pos) / P + 1) * P - m0 else L) L W 0
          else
            ladCheckGe v pos (if ((m0 + pos) / P + 1) * P - m0 < L then ((m0 + pos) / P + 1) * P - m0 else L) L W ((m0 + pos) / P - Lu)) &&
         ladCheckLe v pos (if ((m0 + pos) / P + 1) * P - m0 < L then ((m0 + pos) / P + 1) * P - m0 else L) L W ((m0 + pos) / P + U)
      then ladCheckTripleLoHi v m0 L W P Lu U (if ((m0 + pos) / P + 1) * P - m0 < L then ((m0 + pos) / P + 1) * P - m0 else L) k else false

def ladCheckTripleBlock (v m0 L W P N Lu U : Nat) : Bool :=
  ladCheckTripleLoHi v m0 L W P Lu U 0 16 &&
    (if m0 + L ≤ N + 1 then true else ladCheckGe v (if m0 ≤ N + 1 then N + 1 - m0 else 0) L L W 0)

def ladRunTripleGo (rem m0 : Nat) (cs : List (Nat × Nat)) (sAcc P N Lu U L W : Nat) : Option Nat :=
  match rem with
  | 0 => some sAcc
  | k + 1 =>
    match ladBlockDivSteps (ladBlockInitDiff1 m0 L W) cs L W 15 with
    | none => none
    | some (v, cs') =>
      if ladCheckTripleBlock v m0 L W P N Lu U then
        ladRunTripleGo k (m0 + L) cs'
          (if m0 ≤ N then ladNegSumFast v (if N + 1 - m0 < L then N + 1 - m0 else L) W sAcc else sAcc)
          P N Lu U L W
      else none

def ladRunTriple (ds : List Nat) (P N Lu U L W blocks : Nat) : Option Nat :=
  ladRunTripleGo blocks 0 (ladInitCarries ds W) 0 P N Lu U L W

def ladCheckPairSub (v m0 L W Q C step pos : Nat) : Nat → Bool
  | 0 => decide (L ≤ pos)
  | k + 1 =>
    if L ≤ pos then true
    else
      if ladCheckLe v pos (if pos + step < L then pos + step else L) L W (((m0 + pos + C) ^ 3) / (4 * Q)) &&
         (if m0 + (if pos + step < L then pos + step else L) ≤ 6000 then true
          else ladCheckGe v (if m0 + pos < 6000 then 6000 - m0 else pos) (if pos + step < L then pos + step else L) L W
            (((m0 + (if pos + step < L then pos + step else L) - 1 - 6000) ^ 3 + 48 * Q - 1) / (48 * Q)))
      then ladCheckPairSub v m0 L W Q C step (if pos + step < L then pos + step else L) k else false

def ladCheckPairBlock (v m0 L W Q C Ng step : Nat) : Bool :=
  (if m0 + L ≤ Ng + 1 then true else ladCheckGe v (if m0 ≤ Ng + 1 then Ng + 1 - m0 else 0) L L W 0) &&
    ladCheckPairSub v m0 L W Q C step 0 64

def ladRunPairGo (rem m0 : Nat) (cs : List (Nat × Nat)) (sAcc Q C Ng L W step : Nat) : Option Nat :=
  match rem with
  | 0 => some sAcc
  | k + 1 =>
    match ladBlockDivSteps (ladBlockInitDiff2 m0 L W) cs L W 15 with
    | none => none
    | some (v, cs') =>
      if ladCheckPairBlock v m0 L W Q C Ng step then
        ladRunPairGo k (m0 + L) cs'
          (if m0 ≤ Ng then ladNegSumFast v (if Ng + 1 - m0 < L then Ng + 1 - m0 else L) W sAcc else sAcc)
          Q C Ng L W step
      else none

def ladRunPair (ds : List Nat) (Q C Ng L W step blocks : Nat) : Option Nat :=
  ladRunPairGo blocks 0 (ladInitCarries ds W) 0 Q C Ng L W step

def ladCheckQuadSub (v m0 L W R Ch step pos : Nat) : Nat → Bool
  | 0 => decide (L ≤ pos)
  | k + 1 =>
    if L ≤ pos then true
    else
      if ladCheckLe v pos (if pos + step < L then pos + step else L) L W (((m0 + pos + Ch) ^ 7) / (1024 * R)) &&
         (if m0 + (if pos + step < L then pos + step else L) ≤ 3000 then true
          else ladCheckGe v (if m0 + pos < 3000 then 3000 - m0 else pos) (if pos + step < L then pos + step else L) L W
            (((m0 + (if pos + step < L then pos + step else L) - 1 - 3000) ^ 7 + 3000000 * R - 1) / (3000000 * R)))
      then ladCheckQuadSub v m0 L W R Ch step (if pos + step < L then pos + step else L) k else false

def ladCheckQuadBlock (v m0 L W R Ch Nh step : Nat) : Bool :=
  (if m0 + L ≤ Nh + 1 then true else ladCheckGe v (if m0 ≤ Nh + 1 then Nh + 1 - m0 else 0) L L W 0) &&
    ladCheckQuadSub v m0 L W R Ch step 0 64

def ladRunQuadGo (rem m0 : Nat) (cs : List (Nat × Nat)) (sAcc R Ch Nh L W step : Nat) : Option Nat :=
  match rem with
  | 0 => some sAcc
  | k + 1 =>
    match ladBlockDivSteps (ladBlockInitDiff4 m0 L W) cs L W 15 with
    | none => none
    | some (v, cs') =>
      if ladCheckQuadBlock v m0 L W R Ch Nh step then
        ladRunQuadGo k (m0 + L) cs'
          (if m0 ≤ Nh then ladNegSumFast v (if Nh + 1 - m0 < L then Nh + 1 - m0 else L) W sAcc else sAcc)
          R Ch Nh L W step
      else none

def ladRunQuad (ds : List Nat) (R Ch Nh L W step blocks : Nat) : Option Nat :=
  ladRunQuadGo blocks 0 (ladInitCarries ds W) 0 R Ch Nh L W step

def ladRunC25From (rem m0 : Nat) (cs : List (Nat × Nat)) (L W : Nat) : Option (List (Nat × Nat)) :=
  match rem with
  | 0 => some cs
  | k + 1 =>
    match ladBlockDivSteps (ladBlockInitDiff8 m0 L W) cs L W 15 with
    | none => none
    | some (v, cs') =>
      if (if m0 + L ≤ 3509 then true else ladCheckGt v (if m0 ≤ 3509 then 3509 - m0 else 0) L L W 0) &&
         (if m0 + L ≤ 4460 then true else ladCheckGt v (if m0 ≤ 4460 then 4460 - m0 else 0) L L W 202121521)
      then ladRunC25From k (m0 + L) cs' L W else none
