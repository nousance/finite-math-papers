module

public import Review.BinaryProductProof.GrowBank
public import Review.BinaryProductProof.GrowPart00
public import Review.BinaryProductProof.GrowPart01
public import Review.BinaryProductProof.GrowPart02
public import Review.BinaryProductProof.GrowPart03
public import Review.BinaryProductProof.GrowPart04
public import Review.BinaryProductProof.GrowPart05
public import Review.BinaryProductProof.GrowPart06
public import Review.BinaryProductProof.GrowPart07
public import Review.BinaryProductProof.GrowPart08
public import Review.BinaryProductProof.GrowPart09
public import Review.BinaryProductProof.GrowPart10
public import Review.BinaryProductProof.GrowPart11
public import Review.BinaryProductProof.GrowPart12
public import Review.BinaryProductProof.GrowPart13
public import Review.BinaryProductProof.GrowPart14
public import Review.BinaryProductProof.GrowPart15

@[expose] public section

/-! # The recurrence of the numbers `L_a` at rank six -/

noncomputable section
namespace SignProjection.Grow.Six

def reps : List Rep :=
  part00 ++ (part01 ++ (part02 ++ (part03 ++ (part04 ++ (part05 ++ (part06 ++ (part07 ++ (part08 ++ (part09 ++ (part10
        ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15 ++ (part16 ++ (part17 ++ (part18 ++ (part19 ++ (part20
        ++ (part21 ++ (part22 ++ (part23 ++ (part24 ++ (part25 ++ (part26 ++ (part27 ++ (part28 ++ (part29 ++ (part30
        ++ (part31 ++ (part32 ++ (part33 ++ (part34 ++ (part35 ++ (part36 ++ (part37 ++ (part38 ++ (part39 ++ (part40
        ++ (part41 ++ (part42 ++ (part43 ++ (part44 ++ (part45 ++ (part46 ++ (part47 ++ (part48 ++ (part49 ++ (part50
        ++ (part51 ++ (part52 ++ (part53 ++ (part54 ++ (part55 ++ (part56 ++ (part57 ++ (part58 ++ (part59 ++ (part60
        ++ (part61)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem reps_length : reps.length = 1547 := by decide +kernel

theorem reps_ok : allOk 0 reps = true :=
  next_part (k := 25) (by decide +kernel) ok00 <|
  next_part (k := 25) (by decide +kernel) ok01 <|
  next_part (k := 25) (by decide +kernel) ok02 <|
  next_part (k := 25) (by decide +kernel) ok03 <|
  next_part (k := 25) (by decide +kernel) ok04 <|
  next_part (k := 25) (by decide +kernel) ok05 <|
  next_part (k := 25) (by decide +kernel) ok06 <|
  next_part (k := 25) (by decide +kernel) ok07 <|
  next_part (k := 25) (by decide +kernel) ok08 <|
  next_part (k := 25) (by decide +kernel) ok09 <|
  next_part (k := 25) (by decide +kernel) ok10 <|
  next_part (k := 25) (by decide +kernel) ok11 <|
  next_part (k := 25) (by decide +kernel) ok12 <|
  next_part (k := 25) (by decide +kernel) ok13 <|
  next_part (k := 25) (by decide +kernel) ok14 <|
  next_part (k := 25) (by decide +kernel) ok15 <|
  next_part (k := 25) (by decide +kernel) ok16 <|
  next_part (k := 25) (by decide +kernel) ok17 <|
  next_part (k := 25) (by decide +kernel) ok18 <|
  next_part (k := 25) (by decide +kernel) ok19 <|
  next_part (k := 25) (by decide +kernel) ok20 <|
  next_part (k := 25) (by decide +kernel) ok21 <|
  next_part (k := 25) (by decide +kernel) ok22 <|
  next_part (k := 25) (by decide +kernel) ok23 <|
  next_part (k := 25) (by decide +kernel) ok24 <|
  next_part (k := 25) (by decide +kernel) ok25 <|
  next_part (k := 25) (by decide +kernel) ok26 <|
  next_part (k := 25) (by decide +kernel) ok27 <|
  next_part (k := 25) (by decide +kernel) ok28 <|
  next_part (k := 25) (by decide +kernel) ok29 <|
  next_part (k := 25) (by decide +kernel) ok30 <|
  next_part (k := 25) (by decide +kernel) ok31 <|
  next_part (k := 25) (by decide +kernel) ok32 <|
  next_part (k := 25) (by decide +kernel) ok33 <|
  next_part (k := 25) (by decide +kernel) ok34 <|
  next_part (k := 25) (by decide +kernel) ok35 <|
  next_part (k := 25) (by decide +kernel) ok36 <|
  next_part (k := 25) (by decide +kernel) ok37 <|
  next_part (k := 25) (by decide +kernel) ok38 <|
  next_part (k := 25) (by decide +kernel) ok39 <|
  next_part (k := 25) (by decide +kernel) ok40 <|
  next_part (k := 25) (by decide +kernel) ok41 <|
  next_part (k := 25) (by decide +kernel) ok42 <|
  next_part (k := 25) (by decide +kernel) ok43 <|
  next_part (k := 25) (by decide +kernel) ok44 <|
  next_part (k := 25) (by decide +kernel) ok45 <|
  next_part (k := 25) (by decide +kernel) ok46 <|
  next_part (k := 25) (by decide +kernel) ok47 <|
  next_part (k := 25) (by decide +kernel) ok48 <|
  next_part (k := 25) (by decide +kernel) ok49 <|
  next_part (k := 25) (by decide +kernel) ok50 <|
  next_part (k := 25) (by decide +kernel) ok51 <|
  next_part (k := 25) (by decide +kernel) ok52 <|
  next_part (k := 25) (by decide +kernel) ok53 <|
  next_part (k := 25) (by decide +kernel) ok54 <|
  next_part (k := 25) (by decide +kernel) ok55 <|
  next_part (k := 25) (by decide +kernel) ok56 <|
  next_part (k := 25) (by decide +kernel) ok57 <|
  next_part (k := 25) (by decide +kernel) ok58 <|
  next_part (k := 25) (by decide +kernel) ok59 <|
  next_part (k := 25) (by decide +kernel) ok60 ok61

theorem ledger : gather reps (blank 11) (fun t => balanced t reps 0) = true := by decide +kernel

end SignProjection.Grow.Six
