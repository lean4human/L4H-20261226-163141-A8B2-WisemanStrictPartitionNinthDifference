def ladRepOnes (N W : Nat) : Nat :=
  (2 ^ (N * W) - 1) / (2 ^ W - 1)

def ladRangeMask (lo hi W val : Nat) : Nat :=
  (ladRepOnes (hi - lo) W * val) <<< (lo * W)

def ladSafeSlots (v N W : Nat) : Bool :=
  let m := ladRangeMask 0 N W (2 ^ (W - 2))
  decide (v < 2 ^ (N * W)) && decide ((((v >>> 1) ^^^ v) &&& m) == m)

def ladShiftAdd (v d N W : Nat) : Option Nat :=
  if ladSafeSlots v N W then
    let shifted := (v % (2 ^ ((N - d) * W))) <<< (d * W)
    let bmask := ladRangeMask d N W (2 ^ (W - 1))
    some (v + shifted - bmask)
  else
    none

def ladDivStepDoubling (v d N W : Nat) : Nat → Option Nat
  | 0 => if d < N then none else some v
  | fuel + 1 =>
    if d < N then
      match ladShiftAdd v d N W with
      | none => none
      | some v' => ladDivStepDoubling v' (2 * d) N W fuel
    else
      some v

def ladCheckGt (v lo hi N W B : Nat) : Bool :=
  if ladSafeSlots v N W then
    let subMask := ladRangeMask lo hi W (B + 1)
    let topMask := ladRangeMask lo hi W (2 ^ (W - 1))
    decide (((v - subMask) &&& topMask) == topMask)
  else
    false

def ladSlot (v i W : Nat) : Nat :=
  (v >>> (i * W)) % (2 ^ W)

def ladCheckNeZero (v lo count W : Nat) : Bool :=
  match count with
  | 0 => true
  | n + 1 =>
    if ladSlot v lo W == 2 ^ (W - 1) then false
    else ladCheckNeZero v (lo + 1) n W

def ladNegSumParity (v idx count W p acc : Nat) : Nat :=
  match count with
  | 0 => acc
  | n + 1 =>
    let bias := 2 ^ (W - 1)
    let x := ladSlot v idx W
    let acc' :=
      if idx % 2 == p then
        if x < bias then acc + (bias - x) else acc
      else
        acc
    ladNegSumParity v (idx + 1) n W p acc'

def ladRunPlain (v kStart count N W : Nat) : Option Nat :=
  match count with
  | 0 => some v
  | n + 1 =>
    match ladDivStepDoubling v (2 * kStart - 1) N W 13 with
    | none => none
    | some v' => ladRunPlain v' (kStart + 1) n N W

def ladRunPosWin (v jStart count M N W : Nat) : Option Nat :=
  match count with
  | 0 => some v
  | n + 1 =>
    let d := 2 * jStart + 1
    match ladDivStepDoubling v d N W 13 with
    | none => none
    | some v' =>
      if ladCheckGt v' (M + 9) (M + 9 + d) N W 0 then
        ladRunPosWin v' (jStart + 1) n M N W
      else
        none

def ladRunMid (v kStart count lo hi N W : Nat) : Option Nat :=
  match count with
  | 0 => some v
  | n + 1 =>
    let d := 2 * kStart - 1
    match ladDivStepDoubling v d N W 13 with
    | none => none
    | some v' =>
      if ladCheckGt v' lo hi N W 0 then
        ladRunMid v' (kStart + 1) n lo hi N W
      else
        none

def ladInitC1 (N W : Nat) : Nat :=
  let bias := 2 ^ (W - 1)
  let base := ladRangeMask 0 N W bias
  base + 1
    - (8 <<< W)
    + (28 <<< (2 * W))
    - (56 <<< (3 * W))
    + (70 <<< (4 * W))
    - (56 <<< (5 * W))
    + (28 <<< (6 * W))
    - (8 <<< (7 * W))
    + (1 <<< (8 * W))

def ladCheckAll : Bool :=
  let W := 96
  let B := 202121521
  let v1 := ladInitC1 4460 W
  match ladRunPlain v1 2 24 4460 W with
  | none => false
  | some v25 =>
    match ladRunPosWin v25 25 15 3500 4460 W with
    | none => false
    | some v40 =>
      if !ladCheckGt v40 1509 3509 4460 W 0 then false
      else if !ladCheckGt v40 1708 4460 4460 W B then false
      else
        let v40t := v40 % (2 ^ (2010 * W))
        match ladRunPosWin v40t 40 60 1500 2010 W with
        | none => false
        | some v100 =>
          if !ladCheckGt v100 1059 1509 2010 W 0 then false
          else if !ladCheckGt v100 1080 1708 2010 W B then false
          else
            match ladRunPosWin v100 100 376 1050 2010 W with
            | none => false
            | some v476 =>
              if !ladCheckGt v476 951 1074 2010 W 0 then false
              else if !ladCheckGt v476 1074 2010 2010 W B then false
              else if !ladCheckNeZero v476 9 942 W then false
              else if !decide (ladNegSumParity v476 0 951 W 0 0 ≤ B) then false
              else if !decide (ladNegSumParity v476 0 951 W 1 0 ≤ B) then false
              else
                let v476t := v476 % (2 ^ (1074 * W))
                match ladRunMid v476t 477 62 951 1074 1074 W with
                | none => false
                | some _ => true
