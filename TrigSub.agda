open import Reals using (RealAnalysis)

module TrigSub (R : RealAnalysis) where

open RealAnalysis R
import Relation.Binary.PropositionalEquality as Eq
open Eq
  using (_≡_; module ≡-Reasoning)

-- Original LHS: 1/√(1+a²) + 1/√(1+b²) + 1/√(1+c²)
LHS : ℝ → ℝ → ℝ → ℝ
LHS a b c =
    (1ℝ / (√ (1ℝ + a * a))) (denom-pos a)
  + (1ℝ / (√ (1ℝ + b * b))) (denom-pos b)
  + (1ℝ / (√ (1ℝ + c * c))) (denom-pos c)

-- Right-triangle substitution for a single variable
term-to-cos : ∀ {a A} → InOpenQuad1 A → tan A ≡ a
            → (1ℝ / (√ (1ℝ + a * a))) (denom-pos a) ≡ cos A
term-to-cos {a} {A} A-in tanA≡a =
  let open ≡-Reasoning in
  begin
    (1ℝ / (√ (1ℝ + a * a))) (denom-pos a)
  ≡⟨ Eq.sym (Eq.subst (λ x → (1ℝ / (√ (1ℝ + x * x))) (denom-pos x)
                     ≡ (1ℝ / (√ (1ℝ + a * a))) (denom-pos a))
                (Eq.sym tanA≡a) Eq.refl) ⟩
    (1ℝ / (√ (1ℝ + (tan A) * (tan A)))) (denom-pos (tan A))
  ≡⟨ Eq.sym (cos-from-tan A-in) ⟩
    cos A
  ∎

-- Full substitution: LHS a b c = cos A + cos B + cos C
lhs-eq-cos-sum : ∀ {a b c A B C}
               → InOpenQuad1 A → InOpenQuad1 B → InOpenQuad1 C
               → tan A ≡ a → tan B ≡ b → tan C ≡ c
               → LHS a b c ≡ cos A + cos B + cos C
lhs-eq-cos-sum A-in B-in C-in tanA≡a tanB≡b tanC≡c =
  Eq.cong₂ _+_
    (Eq.cong₂ _+_ (term-to-cos A-in tanA≡a) (term-to-cos B-in tanB≡b))
    (term-to-cos C-in tanC≡c)