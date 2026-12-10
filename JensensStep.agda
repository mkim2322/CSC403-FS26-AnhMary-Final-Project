open import Reals using (RealAnalysis)

module JensensStep (R : RealAnalysis) where

open RealAnalysis R
open import Data.Product using (_×_; _,_)
open import Function.Bundles using (_↔_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; trans; cong; subst; module ≡-Reasoning)

module CosBound
  {A B C : ℝ}
  (A-in : InOpenQuad1 A)
  (B-in : InOpenQuad1 B)
  (C-in : InOpenQuad1 C)
  (sum-π : A + B + C ≡ π)
  where

  open ≡-Reasoning

  -- cos((A + B + C) / 3) = cos(π / 3) = 1/2
  rhs-eq-1/2 : cos (((A + B + C) / 3ℝ) 3≢0) ≡ 1/2
  rhs-eq-1/2 =
    begin
      cos (((A + B + C) / 3ℝ) 3≢0)
    ≡⟨ cong (λ x → cos ((x / 3ℝ) 3≢0)) sum-π ⟩
      cos π/3
    ≡⟨ cos-π/3 ⟩
      1/2
    ∎

  -- (cos A + cos B + cos C) / 3 ≤ 1/2
  cos-avg-≤-1/2 : (((cos A + cos B + cos C) / 3ℝ) 3≢0) ≤ℝ 1/2
  cos-avg-≤-1/2 =
    subst (λ rhs → (((cos A + cos B + cos C) / 3ℝ) 3≢0) ≤ℝ rhs)
          rhs-eq-1/2
          (jensen-cos-3 A-in B-in C-in)

  -- Multiply by 3: cos A + cos B + cos C ≤ 3/2
  cos-sum-≤-3/2 : (cos A + cos B + cos C) ≤ℝ 3/2
  cos-sum-≤-3/2 = mul-3-≤ cos-avg-≤-1/2

  -- Equality forces A = B = C = π/3
  cos-sum-eq→angles-π/3 : (cos A + cos B + cos C ≡ 3/2)
                        → (A ≡ π/3) × (B ≡ π/3) × (C ≡ π/3)
  cos-sum-eq→angles-π/3 cos-sum≡3/2 =
    let
      avg≡1/2     = Function.Bundles.Inverse.from mul-3-≡ cos-sum≡3/2
      avg≡cos-avg = Relation.Binary.PropositionalEquality.trans avg≡1/2
                       (Relation.Binary.PropositionalEquality.sym rhs-eq-1/2)
      eq-AB-BC    = Function.Bundles.Inverse.to
                      (jensen-cos-3-eq A-in B-in C-in) avg≡cos-avg
    in
    Function.Bundles.Inverse.to (angles-eq-π/3 sum-π) eq-AB-BC
    -- Function.Bundles.Inverse: ↔ 