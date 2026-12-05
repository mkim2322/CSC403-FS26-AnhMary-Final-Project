-- Compiler configuration:
--   --safe       disallows unsafe features such as postulates.
--   --without-K  disables K-style reasoning about identity types.
{-# OPTIONS --safe --without-K #-}

-- This is the top-level module containing all definitions in this file.
module JensenTwo where

-- Import propositional equality (_≡_), which is used for the statement
-- that the probability weights t and s add up to 1#.
open import Relation.Binary.PropositionalEquality using (_≡_)

-- An abstract ordered algebraic structure.
-- Set₁ is the universe above Set; the record contains a field whose type is Set.
record OrderedStructure : Set₁ where

  -- Declare infix precedence for each binary operator.
  -- Larger numbers bind more tightly. Thus t * x + s * y means
  -- (t * x) + (s * y).
  infix  4 _≤_
  infixl 6 _+_
  infixl 7 _*_

  -- Every declaration after "field" is a component required in this record.
  field
    -- The set of elements, or type, on which the structure is defined.
    -- Agda calls types "Set".
    Carrier : Set

    -- The binary order relation. "x ≤ y" is a type (a proposition),
    -- and a value of that type is evidence or a proof that x is at most y.
    _≤_ : Carrier → Carrier → Set

    -- Distinguished elements of the carrier. These are named 0# and 1#
    -- to distinguish structure constants from numeric literals for
    -- other types.
    0# 1# : Carrier

    -- Binary addition and multiplication operations.
    -- Each takes two Carrier values and returns a Carrier value.
    _+_ _*_ : Carrier → Carrier → Carrier

    -- Reflexivity: every element is less than or equal to itself.
    -- {x} marks x as an implicit, inferred argument.
    ≤-refl : ∀ {x} → x ≤ x

    -- Transitivity: if x ≤ y and y ≤ z, then x ≤ z.
    ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z

    -- Addition monotonicity: if x ≤ y and u ≤ v, then
    -- x + u ≤ y + v.
    +-mono : ∀ {x y u v} → x ≤ y → u ≤ v → x + u ≤ y + v

    -- Multiplication monotonicity: multiplying an inequality x ≤ y by
    -- a nonnegative t preserves the inequality. This is why 0# ≤ t
    -- is required in the convexity assumptions.
    *-mono : ∀ {t x y} → 0# ≤ t → x ≤ y → t * x ≤ t * y

-- Create a module parameterized by one particular ordered structure S.
-- Every definition below will use the carrier, operations, and proof fields
-- supplied by S.
module Jensen (S : OrderedStructure) where

  -- Open S's record fields in the current module. Carrier is renamed to ℝ
  -- for readability; it does not necessarily mean the standard real type.
  open OrderedStructure S renaming (Carrier to ℝ)

  -- Convex is a predicate: given a function f, Convex f is the type of
  -- proofs showing that f has the required convexity property.
  Convex : (ℝ → ℝ) → Set
  Convex f =
    -- For all weights t and s and values x and y, assume:
    -- 1. t is nonnegative,
    -- 2. s is nonnegative,
    -- 3. t and s sum to 1#.
    ∀ (t s x y : ℝ) → 0# ≤ t → 0# ≤ s → t + s ≡ 1#
    -- Then prove that f at the weighted average is at most the
    -- weighted average of the function values.
    → f (t * x + s * y) ≤ t * f x + s * f y

  -- An inductive type representing finite distributions built from
  -- pure values or mixtures of two smaller distributions.
  data Dist : Set where
    -- A pure distribution contains exactly one value x.
    pure : ℝ → Dist

    -- A mixture constructor stores weights t and s, proofs that the
    -- weights are nonnegative and sum to 1#, and two sub-distributions.
    -- As an inductive constructor, mix can contain smaller Dist values.
    mix : (t s : ℝ) → 0# ≤ t → 0# ≤ s → t + s ≡ 1# → Dist → Dist → Dist

  -- Convert a distribution into its weighted mean.
  mean : Dist → ℝ

  -- The mean of pure x is simply x.
  mean (pure x) = x

  -- The mean of a mixture is the weighted sum of its sub-distribution means.
  -- The underscores discard the three weight-proof components, since they
  -- are not needed in this numerical computation.
  mean (mix t s _ _ _ d e) = t * mean d + s * mean e

  -- Apply a function f and take its weighted expected value over a distribution.
  -- This function takes f first and a distribution second.
  expect : (ℝ → ℝ) → Dist → ℝ

  -- In a pure distribution, f has only one possible value: f x.
  expect f (pure x) = f x

  -- In a mixture, compute the weighted expected values for both branches.
  -- The weight proofs in positions 3 through 5 are discarded with underscores.
  expect f (mix t s _ _ _ d e) = t * expect f d + s * expect f e

  -- Jensen's theorem: for every convex f and every distribution d,
  -- f applied to the mean is at most the expected value of f over d.
  jensen : (f : ℝ → ℝ) → Convex f → (d : Dist) → f (mean d) ≤ expect f d

  -- Base case: a pure distribution has no alternatives. Its mean and
  -- expected f-value are both f x, so the result follows from ≤-refl.
  jensen f cf (pure x) = ≤-refl

  -- Inductive mixture case. t and s are weights, 0≤t and 0≤s are proofs
  -- of nonnegativity, t+s≡1 is the proof that they sum to one, and d/e
  -- are the two sub-distributions.
  jensen f cf (mix t s 0≤t 0≤s t+s≡1 d e) =

    -- ≤-trans joins two inequality steps:
    -- f(mean mixture) ≤ weighted f(means)
    -- weighted f(means) ≤ weighted expectations
    ≤-trans

      -- First inequality: apply the convexity witness cf to the means of d
      -- and e. Convexity turns f(t * mean d + s * mean e) into the weighted
      -- sum t * f(mean d) + s * f(mean e).
      (cf t s (mean d) (mean e) 0≤t 0≤s t+s≡1)

      -- Second inequality: apply Jensen recursively to d and e, multiply
      -- each result by its nonnegative weight, then add the two inequalities.
      (+-mono
        -- Left branch:
        -- jensen f cf d proves f(mean d) ≤ expect f d.
        -- Because 0 ≤ t, *-mono gives
        -- t * f(mean d) ≤ t * expect f d.
        (*-mono 0≤t (jensen f cf d))

        -- Right branch:
        -- jensen f cf e proves f(mean e) ≤ expect f e.
        -- Because 0 ≤ s, *-mono gives
        -- s * f(mean e) ≤ s * expect f e.
        (*-mono 0≤s (jensen f cf e)))
