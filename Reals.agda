module Reals where

open import Level using (0ℓ)
open import Data.Integer using (ℤ; +_)
open import Data.Product using (∃; _×_; Σ-syntax)
open import Function.Bundles using (_↔_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

record RealAnalysis : Set₁ where
  field
    -- 1. Underlying Commutative Ring of Real Numbers (from agda-stdlib)
    commRing : CommutativeRing 0ℓ 0ℓ

  open CommutativeRing commRing public
    renaming
      ( Carrier to ℝ
      ; _≈_     to _≈ℝ_
      ; 0#      to 0ℝ
      ; 1#      to 1ℝ
      )

  field
    -- Propositional equality coincides with ring equality
    ≈→≡ : ∀ {x y} → x ≈ℝ y → x ≡ y

    -- 2. Partial Order on ℝ (from agda-stdlib)
    poset : Poset 0ℓ 0ℓ 0ℓ

    -- Strict order < and its relationship to ≤
    _<ℝ_ : ℝ → ℝ → Set
    _≤ℝ_ : ℝ → ℝ → Set

    -- 3. Field division (for non-zero denominators) & square root
    _/_  : ℝ → (y : ℝ) → y ≢ 0ℝ → ℝ
    √_   : ℝ → ℝ

    -- 4. Integer embedding into ℝ (for periodicity k * π, k ∈ ℤ)
    ℤ→ℝ : ℤ → ℝ

    -- 5. Constants
    π : ℝ
    π>0 : 0ℝ <ℝ π

  -- Convenient shorthands for 2, 3, and π/2
  2ℝ : ℝ
  2ℝ = 1ℝ + 1ℝ

  3ℝ : ℝ
  3ℝ = 2ℝ + 1ℝ

  field
    2≢0 : 2ℝ ≢ 0ℝ
    3≢0 : 3ℝ ≢ 0ℝ
    3>0 : 0ℝ <ℝ 3ℝ

  π/2 : ℝ
  π/2 = (π / 2ℝ) 2≢0

  π/3 : ℝ
  π/3 = (π / 3ℝ) 3≢0

  3π/2 : ℝ
  3π/2 = ((3ℝ * π) / 2ℝ) 2≢0

  1/2 : ℝ
  1/2 = (1ℝ / 2ℝ) 2≢0

  3/2 : ℝ
  3/2 = (3ℝ / 2ℝ) 2≢0

  -- Open interval (0, π/2)
  InOpenQuad1 : ℝ → Set
  InOpenQuad1 x = (0ℝ <ℝ x) × (x <ℝ π/2)

  field
    -- 6. Trigonometric functions
    tan    : ℝ → ℝ
    cos    : ℝ → ℝ
    arctan : ℝ → ℝ

    -- arctan maps positive reals into (0, π/2) and is a right-inverse of tan
    arctan-in-quad1 : ∀ {x} → 0ℝ <ℝ x → InOpenQuad1 (arctan x)
    tan-arctan      : ∀ {x} → 0ℝ <ℝ x → tan (arctan x) ≡ x

    -- Step 1: Equality case arithmetic helpers
    √3>0            : 0ℝ <ℝ (√ 3ℝ)
    √3-sq           : (√ 3ℝ) * (√ 3ℝ) ≡ 3ℝ
    eq-case-eval    : (p : (√ (1ℝ + (√ 3ℝ) * (√ 3ℝ))) ≢ 0ℝ)
                    → (1ℝ / (√ (1ℝ + (√ 3ℝ) * (√ 3ℝ)))) p
                    + (1ℝ / (√ (1ℝ + (√ 3ℝ) * (√ 3ℝ)))) p
                    + (1ℝ / (√ (1ℝ + (√ 3ℝ) * (√ 3ℝ)))) p
                    ≡ 3/2

    -- Step 2: Tangent identities & periodicity
    -- (a) Tangent sum identity: tan(A + B) = (tan A + tan B) / (1 - tan A * tan B)
    tan-sum : ∀ {A B} (nz : (1ℝ - (tan A * tan B)) ≢ 0ℝ)
            → tan (A + B) ≡ ((tan A + tan B) / (1ℝ - (tan A * tan B))) nz

    -- Algebraic rearrangement of a + b + c = a*b*c into (a + b) / (1 - a*b) = -c
    abc-rearrange : ∀ {a b c}
                  → 0ℝ <ℝ a → 0ℝ <ℝ b → 0ℝ <ℝ c
                  → a + b + c ≡ a * b * c
                  → Σ[ nz ∈ ((1ℝ - (a * b)) ≢ 0ℝ) ]
                      (((a + b) / (1ℝ - (a * b))) nz ≡ - c)

    -- (b) Odd symmetry of tan: -tan(x) = tan(-x)
    tan-odd : ∀ x → - (tan x) ≡ tan (- x)

    -- (c) Periodicity of tan: tan α = tan β → ∃ k ∈ ℤ, α - β = k * π
    tan-periodic : ∀ {α β} → tan α ≡ tan β → ∃ λ (k : ℤ) → (α - β) ≡ (ℤ→ℝ k) * π

    -- (d) Algebraic identity: (A + B) - (- C) = A + B + C
    sub-neg-assoc : ∀ A B C → (A + B) - (- C) ≡ A + B + C

    -- (e) Bounding the sum of 3 angles in (0, π/2): 0 < A + B + C < 3π/2
    sum-quad1-bounds : ∀ {A B C}
                     → InOpenQuad1 A → InOpenQuad1 B → InOpenQuad1 C
                     → (0ℝ <ℝ (A + B + C)) × ((A + B + C) <ℝ 3π/2)

    -- (f) Isolating k ∈ ℤ from 0 < k*π < 3π/2 forces k ≡ + 1
    isolate-k : ∀ {k : ℤ}
              → (0ℝ <ℝ ((ℤ→ℝ k) * π)) × (((ℤ→ℝ k) * π) <ℝ 3π/2)
              → k ≡ + 1

    one-times-π : (ℤ→ℝ (+ 1)) * π ≡ π

    -- Step 3: Right-triangle identity cos(A) = 1 / √(1 + tan²(A))
    denom-pos : ∀ a → (√ (1ℝ + a * a)) ≢ 0ℝ
    cos-from-tan : ∀ {A} → InOpenQuad1 A
                 → cos A ≡ (1ℝ / (√ (1ℝ + (tan A) * (tan A)))) (denom-pos (tan A))

    -- Step 3(b): Jensen's Inequality for concave cos on (0, π/2)
    jensen-cos-3 : ∀ {A B C}
                 → InOpenQuad1 A → InOpenQuad1 B → InOpenQuad1 C
                 → (((cos A + cos B + cos C) / 3ℝ) 3≢0) ≤ℝ cos (((A + B + C) / 3ℝ) 3≢0)

    -- Equality condition for strict concavity of cos in Jensen's inequality
    jensen-cos-3-eq : ∀ {A B C}
                    → InOpenQuad1 A → InOpenQuad1 B → InOpenQuad1 C
                    → ((((cos A + cos B + cos C) / 3ℝ) 3≢0) ≡ cos (((A + B + C) / 3ℝ) 3≢0))
                    ↔ ((A ≡ B) × (B ≡ C))

    cos-π/3 : cos π/3 ≡ 1/2
    tan-π/3 : tan π/3 ≡ √ 3ℝ

    -- Step 4: Multiplying inequality by 3 > 0 and equality transport
    mul-3-≤ : ∀ {x} → ((x / 3ℝ) 3≢0) ≤ℝ 1/2 → x ≤ℝ 3/2
    mul-3-≡ : ∀ {x} → (((x / 3ℝ) 3≢0) ≡ 1/2) ↔ (x ≡ 3/2)

    -- If A = B = C and A + B + C = π, then A = B = C = π/3
    angles-eq-π/3 : ∀ {A B C}
                  → A + B + C ≡ π
                  → ((A ≡ B) × (B ≡ C))
                  ↔ ((A ≡ π/3) × (B ≡ π/3) × (C ≡ π/3))

    -- Injectivity of tan on (0, π/2) for the equality iff
    tan-eq-√3 : ∀ {A} → InOpenQuad1 A → (A ≡ π/3) ↔ (tan A ≡ √ 3ℝ)