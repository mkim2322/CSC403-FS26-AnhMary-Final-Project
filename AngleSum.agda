open import Reals using (RealAnalysis)

module AngleSum (R : RealAnalysis) where

open RealAnalysis R
open import Data.Integer using (ℤ; +_)
open import Data.Product using (_×_; _,_; Σ-syntax)
import Relation.Binary.PropositionalEquality as Eq
open Eq
  using (_≡_; _≢_; module ≡-Reasoning)

module Proof
  (a b c : ℝ)
  (a>0 : 0ℝ <ℝ a)
  (b>0 : 0ℝ <ℝ b)
  (c>0 : 0ℝ <ℝ c)
  (cond : a + b + c ≡ a * b * c)
  where

  open ≡-Reasoning

  -- Define A = arctan(a), B = arctan(b), C = arctan(c) ∈ (0, π/2)
  A : ℝ
  A = arctan a

  B : ℝ
  B = arctan b

  C : ℝ
  C = arctan c

  A-in : InOpenQuad1 A
  A-in = arctan-in-quad1 a>0

  B-in : InOpenQuad1 B
  B-in = arctan-in-quad1 b>0

  C-in : InOpenQuad1 C
  C-in = arctan-in-quad1 c>0

  tanA≡a : tan A ≡ a
  tanA≡a = tan-arctan a>0

  tanB≡b : tan B ≡ b
  tanB≡b = tan-arctan b>0

  tanC≡c : tan C ≡ c
  tanC≡c = tan-arctan c>0

  -- Step Two, Parts A & B:
  -- Rearrange a + b + c = abc, apply Tangent Sum Identity (proven in TanSum.agda),
  -- and apply Odd Symmetry to get tan(A + B) = tan(-C).
  tan-sum-eq-tan-neg : tan (A + B) ≡ tan (- C)
  tan-sum-eq-tan-neg =
    let
      P : ℝ → ℝ → Set
      P x y = Σ[ nz ∈ ((1ℝ - (x * y)) ≢ 0ℝ) ]
                (((x + y) / (1ℝ - (x * y))) nz ≡ - c)

      p-ab : P a b
      p-ab = abc-rearrange a>0 b>0 c>0 cond

      -- Transport the rearrangement from (a, b) to (tan A, tan B)
      p-tan : P (tan A) (tan B)
      p-tan = Eq.subst (λ x → P x (tan B)) (Eq.sym tanA≡a)
                (Eq.subst (λ y → P a y) (Eq.sym tanB≡b) p-ab)

      (nz-tan , rearranged-tan) = p-tan
    in
    begin
      tan (A + B)
    ≡⟨ tan-sum nz-tan ⟩
      ((tan A + tan B) / (1ℝ - (tan A * tan B))) nz-tan
    ≡⟨ rearranged-tan ⟩
      - c
    ≡⟨ Eq.cong -_ (Eq.sym tanC≡c) ⟩
      - (tan C)
    ≡⟨ tan-odd C ⟩
      tan (- C)
    ∎

  -- Step Two, Parts C & D:
  -- Apply Periodicity, bound 0 < A + B + C < 3π/2, and isolate k = 1.
  angle-sum-is-π : A + B + C ≡ π
  angle-sum-is-π =
    let
      -- Periodicity: (A + B) - (-C) = k * π for some k ∈ ℤ
      (k , k-eq) = tan-periodic tan-sum-eq-tan-neg

      -- Simplify (A + B) - (-C) to A + B + C
      sum-eq-kπ : A + B + C ≡ (ℤ→ℝ k) * π
      sum-eq-kπ = Eq.trans (Eq.sym (sub-neg-assoc A B C)) k-eq

      -- Bound the sum: 0 < A + B + C < 3π/2
      sum-bounds : (0ℝ <ℝ (A + B + C)) × ((A + B + C) <ℝ 3π/2)
      sum-bounds = sum-quad1-bounds A-in B-in C-in

      -- Substitute A + B + C = k * π into the bounds
      kπ-bounds : (0ℝ <ℝ ((ℤ→ℝ k) * π)) × (((ℤ→ℝ k) * π) <ℝ 3π/2)
      kπ-bounds = Eq.subst (λ x → (0ℝ <ℝ x) × (x <ℝ 3π/2)) sum-eq-kπ sum-bounds

      -- Isolate k ∈ ℤ: k = 1
      k≡1 : k ≡ + 1
      k≡1 = isolate-k kπ-bounds
    in
    begin
      A + B + C
    ≡⟨ sum-eq-kπ ⟩
      (ℤ→ℝ k) * π
    ≡⟨ Eq.cong (λ m → (ℤ→ℝ m) * π) k≡1 ⟩
      (ℤ→ℝ (+ 1)) * π
    ≡⟨ one-times-π ⟩
      π
    ∎