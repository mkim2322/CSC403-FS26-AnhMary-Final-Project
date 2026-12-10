open import Reals using (RealAnalysis)

module IMOProblem4Proof (R : RealAnalysis) where

open RealAnalysis R
open import AngleSum R as AS
open import TrigSub R
open import JensensStep R as JS

open import Data.Product using (_×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

------------------------------------------------------------------------
-- Step One: Plug in a = b = c = √3 to show 3/2 is attainable
------------------------------------------------------------------------

step1-equality-attainable : LHS (√ 3ℝ) (√ 3ℝ) (√ 3ℝ) ≡ 3/2
step1-equality-attainable = eq-case-eval (denom-pos (√ 3ℝ))

------------------------------------------------------------------------
-- Main IMO Theorem: Inequality and Equality Characterization
------------------------------------------------------------------------

module Main
  (a b c : ℝ)
  (a>0 : 0ℝ <ℝ a)
  (b>0 : 0ℝ <ℝ b)
  (c>0 : 0ℝ <ℝ c)
  (cond : a + b + c ≡ a * b * c)
  where

  open AS.Proof a b c a>0 b>0 c>0 cond
  open JS.CosBound A-in B-in C-in angle-sum-is-π
  open ≡-Reasoning

  -- Rewrite LHS as cos A + cos B + cos C
  lhs≡cos : LHS a b c ≡ cos A + cos B + cos C
  lhs≡cos = lhs-eq-cos-sum A-in B-in C-in tanA≡a tanB≡b tanC≡c

  -- Final Inequality: 1/√(1+a²) + 1/√(1+b²) + 1/√(1+c²) ≤ 3/2
  imo-inequality : LHS a b c ≤ℝ 3/2
  imo-inequality = subst (λ x → x ≤ℝ 3/2)
    (Relation.Binary.PropositionalEquality.sym lhs≡cos) cos-sum-≤-3/2

  -- Equality holds if and only if a = b = c = √3
  imo-equality-iff : (LHS a b c ≡ 3/2) ⇔ ((a ≡ √ 3ℝ) × (b ≡ √ 3ℝ) × (c ≡ √ 3ℝ))
  imo-equality-iff = mk⇔ to-dir from-dir
    where
      to-dir : LHS a b c ≡ 3/2 → (a ≡ √ 3ℝ) × (b ≡ √ 3ℝ) × (c ≡ √ 3ℝ)
      to-dir lhs≡3/2 =
        let
          cos-sum≡3/2             = Relation.Binary.PropositionalEquality.trans
                                      (Relation.Binary.PropositionalEquality.sym lhs≡cos)
                                      lhs≡3/2
          (A≡π/3 , B≡π/3 , C≡π/3) = cos-sum-eq→angles-π/3 cos-sum≡3/2
          a≡√3 = Relation.Binary.PropositionalEquality.trans
            (Relation.Binary.PropositionalEquality.sym tanA≡a)
            (Function.Bundles.Inverse.to (tan-eq-√3 A-in) A≡π/3)
          b≡√3 = Relation.Binary.PropositionalEquality.trans
            (Relation.Binary.PropositionalEquality.sym tanB≡b)
            (Function.Bundles.Inverse.to (tan-eq-√3 B-in) B≡π/3)
          c≡√3 = Relation.Binary.PropositionalEquality.trans
            (Relation.Binary.PropositionalEquality.sym tanC≡c)
            (Function.Bundles.Inverse.to (tan-eq-√3 C-in) C≡π/3)
        in
        (a≡√3 , b≡√3 , c≡√3)

      from-dir : (a ≡ √ 3ℝ) × (b ≡ √ 3ℝ) × (c ≡ √ 3ℝ) → LHS a b c ≡ 3/2
      from-dir (a≡√3 , b≡√3 , c≡√3) =
        begin
          LHS a b c
        ≡⟨ cong₂ (λ x y → LHS x y c) a≡√3 b≡√3 ⟩
          LHS (√ 3ℝ) (√ 3ℝ) c
        ≡⟨ cong (LHS (√ 3ℝ) (√ 3ℝ)) c≡√3 ⟩
          LHS (√ 3ℝ) (√ 3ℝ) (√ 3ℝ)
        ≡⟨ step1-equality-attainable ⟩
          3/2
        ∎