module Jensens-Inequality-Gemini where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; length)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational as ℚ 
  using (ℚ; 0ℚ; 1ℚ; -_; 1/_; _+_; _*_; _-_; _≤_)
open import Data.Rational.Properties as ℚProps
  using (_≡?_; ≤-refl; ≤-trans; +-mono-≤)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality as Eq
  using (_≡_; _≢_; refl; sym; cong; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)

------------------------------------------------------------------------
-- 1. Real / Rational Number Setup (Zero Postulates via agda-stdlib!)
------------------------------------------------------------------------
-- Note: agda-stdlib has no built-in ℝ, so we bind ℝ to Data.Rational (ℚ),
-- which provides a complete postulate-free ordered field in the stdlib.
-- (To generalize to ℝ later, move these imports into a module parameter.)

ℝ : Set
ℝ = ℚ

0ℝ : ℝ
0ℝ = 0ℚ

1ℝ : ℝ
1ℝ = 1ℚ

decEq : (a b : ℝ) → Dec (a ≡ b)
decEq = _≡?_

-- Division by a non-zero number using stdlib's reciprocal (1/_)
_/_ : (a b : ℝ) → b ≢ 0ℝ → ℝ
_/_ a b _ = a * (1/ b)

-- greater number = stronger (pemdas), grouped first

------------------------------------------------------------------------
-- 2. Definitions
------------------------------------------------------------------------

IsConvex : (ℝ → ℝ) → Set
IsConvex f = ∀ (x y t : ℝ) → 0ℝ ≤ t → t ≤ 1ℝ →
  f (t * x + (1ℝ - t) * y) ≤ t * f x + (1ℝ - t) * f y
-- defines a convex function f
-- t represents the weight (proportion of x and y) between 0 and 1
-- the first part f(t * x + (1𝐑 - t) * y) stands for the weighted average of x and y (point b/w x and y)
-- the second part t * f x + (1𝐑 - t) * f y stands for the weighted average of the function values

AllNonNeg : List (ℝ × ℝ) → Set
AllNonNeg [] = ⊤
AllNonNeg ((w , _) ∷ rest) = (0ℝ ≤ w) × AllNonNeg rest
-- represents a set with pairs
-- the first number of the pair must be non negative (most likely will represent the weighted value) 
-- the second number may be negative (probably the input x value)
-- final part of the list should end with [] to show there's no more items in the list
-- recursive call at the end to check the other pairs 
-- ∷ means "followed by the rest of the list"

sumW : List (ℝ × ℝ) → ℝ
sumW [] = 0ℝ
sumW ((w , _) ∷ rest) = w + sumW rest
-- adds the 1st number of each pair
-- sum W [] = 0 means sum of an empty list = zero
-- sum of Weights (?)

weightedSum : (ℝ → ℝ) → List (ℝ × ℝ) → ℝ
weightedSum g [] = 0ℝ
weightedSum g ((w , x) ∷ rest) = w * g x + weightedSum g rest
-- weighted sum of outputs
-- takes weight * output, adds all of them up
-- if weighted sum = 1, it's a weighted average

normalize : (c : ℝ) → c ≢ 0ℝ → List (ℝ × ℝ) → List (ℝ × ℝ)
normalize c cNonZero [] = []
normalize c cNonZero ((w , x) ∷ rest) = ((w / c) , x) ∷ normalize c cNonZero rest
-- normalize: divide by c
-- normalize empty list, remains empty
-- divide by c only on first value (weight), keep the input value
-- this allows the weighted sum to become a weighted average (= 1)

------------------------------------------------------------------------
-- 3. Algebraic & Order Helper Lemmas
------------------------------------------------------------------------

0≢1 : 0ℝ ≢ 1ℝ
0≢1 ()

*-mono-≤ : ∀ {a b c} → 0ℝ ≤ c → a ≤ b → (c * a) ≤ (c * b)
*-mono-≤ c≥0 a≤b = ℚProps.*-monoʳ-≤-nonNeg _ c≥0 a≤b

1-w-nonneg : ∀ {w} → w ≤ 1ℝ → 0ℝ ≤ (1ℝ - w)
1-w-nonneg {w} w≤1 = ℚProps.≤-trans (ℚProps.≤-reflexive (sym (ℚProps.+-inverseʳ w)))
                       (ℚProps.+-monoˡ-≤ (- w) w≤1)

weight-bound : ∀ {w s} → 0ℝ ≤ w → 0ℝ ≤ s → w + s ≡ 1ℝ → w ≤ 1ℝ
weight-bound {w} {s} _ s≥0 w+s≡1 =
  subst (w ≤_) w+s≡1 (subst (_≤ w + s) (ℚProps.+-identityʳ w) (ℚProps.+-monoʳ-≤ w s≥0))

-- Helper: reciprocal of a positive number is non-negative (proven directly without version-specific lemma names)
1/-nonneg : ∀ {c} → (nz : c ≢ 0ℝ) → 0ℝ ≤ c → 0ℝ ≤ (1/ c)
1/-nonneg {c} nz c≥0 with ℚProps.≤-total 0ℝ (1/ c)
... | Data.Sum.inj₁ 0≤1/c = 0≤1/c
... | Data.Sum.inj₂ 1/c≤0 = ⊥-elim (1≰0 1≤0)
  where
    1≰0 : ¬ (1ℝ ≤ 0ℝ)
    1≰0 ()

    1≤0 : 1ℝ ≤ 0ℝ
    1≤0 = subst₂ _≤_ (ℚProps.*-inverseʳ nz) (ℚProps.*-zeroʳ c) (*-mono-≤ c≥0 1/c≤0)

-- Proven: normalizing by a nonnegative will give you a nonnegative
norm-nonneg : ∀ {w rest} (nonzero : (1ℝ - w) ≢ 0ℝ) → 0ℝ ≤ (1ℝ - w) → AllNonNeg rest → AllNonNeg (normalize (1ℝ - w) nonzero rest)
norm-nonneg {rest = []} _ _ tt = tt
norm-nonneg {w} {rest = (wi , _) ∷ xs} nonzero 1-w≥0 (wi≥0 , xsNonNeg) =
  (*-mono-≤ wi≥0 (1/-nonneg nonzero 1-w≥0) , norm-nonneg nonzero 1-w≥0 xsNonNeg)

-- Helper: c * (a * (1/ c)) ≡ a
mul-div-cancel : ∀ (c a : ℝ) → (nz : c ≢ 0ℝ) → c * (a * (ℚ.1/ c)) ≡ a
mul-div-cancel c a nz = begin
  c * (a * (1/ c))   ≡⟨ sym (ℚProps.*-assoc c a (1/ c)) ⟩
  (c * a) * (1/ c)   ≡⟨ cong (_* (1/ c)) (ℚProps.*-comm c a) ⟩
  a * 1ℝ               ≡⟨ ℚProps.*-identityʳ a ⟩
  a                    ∎
  where open Eq.≡-Reasoning

-- Helper: (1 - w) * sumW (normalize (1 - w) nz rest) ≡ sumW rest
sumW-norm-scale : ∀ {w rest} (nz : (1ℝ - w) ≢ 0ℝ) →
  (1ℝ - w) * sumW (normalize (1ℝ - w) nz rest) ≡ sumW rest
sumW-norm-scale {rest = []} _ = ℚProps.*-zeroʳ _
sumW-norm-scale {w} {rest = (wi , _) ∷ xs} nz = begin
  (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) + sumW (normalize (1ℝ - w) nz xs))
    ≡⟨ ℚProps.*-distribˡ-+ (1ℝ - w) _ _ ⟩
  (1ℝ - w) * (wi * (ℚ.1/ (1ℝ - w))) + (1ℝ - w) * sumW (normalize (1ℝ - w) nz xs)
    ≡⟨ Eq.cong₂ _+_ (mul-div-cancel (1ℝ - w) wi nz) (sumW-norm-scale nz) ⟩
  wi + sumW xs
    ∎
  where open Eq.≡-Reasoning

-- Proven: normalizing by remaining weights after first weight will result in a sum of weights of 1
norm-sum-1 : ∀ {w rest} → w + sumW rest ≡ 1ℝ → (nonzero : (1ℝ - w) ≢ 0ℝ) → sumW (normalize (1ℝ - w) nonzero rest) ≡ 1ℝ
norm-sum-1 {w} {rest} sum1 nz = begin
  sumW (normalize (1ℝ - w) nz rest)
    ≡⟨ sym (ℚProps.*-identityˡ _) ⟩
  1ℝ * sumW (normalize (1ℝ - w) nz rest)
    ≡⟨ cong (_* sumW (normalize (1ℝ - w) nz rest)) (sym (ℚProps.*-inverseˡ nz)) ⟩
  ((ℚ.1/ (1ℝ - w)) * (1ℝ - w)) * sumW (normalize (1ℝ - w) nz rest)
    ≡⟨ ℚProps.*-assoc (ℚ.1/ (1ℝ - w)) (1ℝ - w) _ ⟩
  (ℚ.1/ (1ℝ - w)) * ((1ℝ - w) * sumW (normalize (1ℝ - w) nz rest))
    ≡⟨ cong ((ℚ.1/ (1ℝ - w)) *_) (sumW-norm-scale nz) ⟩
  (ℚ.1/ (1ℝ - w)) * sumW rest
    ≡⟨ cong ((ℚ.1/ (1ℝ - w)) *_) rest≡1-w ⟩
  (ℚ.1/ (1ℝ - w)) * (1ℝ - w)
    ≡⟨ ℚProps.*-inverseˡ nz ⟩
  1ℝ
    ∎
  where
    open Eq.≡-Reasoning
    rest≡1-w : sumW rest ≡ 1ℝ - w
    rest≡1-w = begin
      sumW rest              ≡⟨ sym (ℚProps.+-identityˡ _) ⟩
      0ℝ + sumW rest         ≡⟨ cong (_+ sumW rest) (sym (ℚProps.+-inverseˡ w)) ⟩
      (- w + w) + sumW rest  ≡⟨ ℚProps.+-assoc (- w) w (sumW rest) ⟩
      - w + (w + sumW rest)  ≡⟨ cong (- w +_) sum1 ⟩
      - w + 1ℝ               ≡⟨ ℚProps.+-comm (- w) 1ℝ ⟩
      1ℝ - w                 ∎

-- General scaling lemma for weightedSum of any function g:
-- (1 - w) * weightedSum g (normalize (1 - w) nz rest) ≡ weightedSum g rest
weightedSum-norm-scale : ∀ {g w rest} (nz : (1ℝ - w) ≢ 0ℝ) →
  (1ℝ - w) * weightedSum g (normalize (1ℝ - w) nz rest) ≡ weightedSum g rest
weightedSum-norm-scale {rest = []} _ = ℚProps.*-zeroʳ _
weightedSum-norm-scale {g} {w} {rest = (wi , xi) ∷ xs} nz = begin
  (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi + weightedSum g (normalize (1ℝ - w) nz xs))
    ≡⟨ ℚProps.*-distribˡ-+ (1ℝ - w) _ _ ⟩
  (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi) + (1ℝ - w) * weightedSum g (normalize (1ℝ - w) nz xs)
    ≡⟨ Eq.cong₂ _+_ term1 (weightedSum-norm-scale nz) ⟩
  wi * g xi + weightedSum g xs
    ∎
  where
    open Eq.≡-Reasoning
    term1 : (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi) ≡ wi * g xi
    term1 = begin
      (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi)
        ≡⟨ sym (ℚProps.*-assoc (1ℝ - w) (wi * (ℚ.1/ (1ℝ - w))) (g xi)) ⟩
      ((1ℝ - w) * (wi * (ℚ.1/ (1ℝ - w)))) * g xi
        ≡⟨ cong (_* g xi) (mul-div-cancel (1ℝ - w) wi nz) ⟩
      wi * g xi
        ∎

-- Proven: multiply back 1-w to get its original contribution back after normalizing (inputs)
split-point : ∀ {w x rest} (nonzero : (1ℝ - w) ≢ 0ℝ) →
  weightedSum (λ z → z) ((w , x) ∷ rest) ≡ w * x + (1ℝ - w) * weightedSum (λ z → z) (normalize (1ℝ - w) nonzero rest)
split-point nz = cong (_ +_) (sym (weightedSum-norm-scale nz))

-- Proven: multiply back 1-w to get its original contribution back after normalizing (outputs)
split-val : ∀ {f w x rest} (nonzero : (1ℝ - w) ≢ 0ℝ) →
  w * f x + (1ℝ - w) * weightedSum f (normalize (1ℝ - w) nonzero rest) ≡ weightedSum f ((w , x) ∷ rest)
split-val nz = cong (_ +_) (weightedSum-norm-scale nz)

-- Helper: if all remaining weights are non-negative and sum to 0, every weighted term is 0
zero-rest-val : ∀ (g : ℝ → ℝ) rest → AllNonNeg rest → sumW rest ≡ 0ℝ → weightedSum g rest ≡ 0ℝ
zero-rest-val g [] _ _ = refl
zero-rest-val g ((wi , xi) ∷ xs) (wi≥0 , xsNonNeg) sum≡0 =
  let
    xs≥0 : 0ℝ ≤ sumW xs
    xs≥0 = sumW-nonneg xsNonNeg
    wi≤0 : wi ≤ 0ℝ
    wi≤0 = subst (wi ≤_) sum≡0 (subst (_≤ wi + sumW xs) (ℚProps.+-identityʳ wi) (ℚProps.+-monoʳ-≤ wi xs≥0))
    wi≡0 : wi ≡ 0ℝ
    wi≡0 = ℚProps.≤-antisym wi≤0 wi≥0
    xs≡0 : sumW xs ≡ 0ℝ
    xs≡0 = begin
      sumW xs         ≡⟨ sym (ℚProps.+-identityˡ _) ⟩
      0ℝ + sumW xs    ≡⟨ cong (_+ sumW xs) (sym wi≡0) ⟩
      wi + sumW xs    ≡⟨ sum≡0 ⟩
      0ℝ              ∎
  in begin
    wi * g xi + weightedSum g xs  ≡⟨ Eq.cong₂ _+_ (cong (_* g xi) wi≡0) (zero-rest-val g xs xsNonNeg xs≡0) ⟩
    0ℝ * g xi + 0ℝ               ≡⟨ cong (_+ 0ℝ) (ℚProps.*-zeroˡ (g xi)) ⟩
    0ℝ + 0ℝ                      ≡⟨ refl ⟩
    0ℝ                           ∎
  where
    open Eq.≡-Reasoning
    sumW-nonneg : ∀ {pairs} → AllNonNeg pairs → 0ℝ ≤ sumW pairs
    sumW-nonneg {[]} _ = ≤-refl
    sumW-nonneg {(wj , _) ∷ ys} (wj≥0 , ysNonNeg) =
      +-mono-≤ wj≥0 (sumW-nonneg ysNonNeg)

-- Proven Base case when w = 1 (all remaining weights are 0)
-- says the function of the weighted average input ≤ the weighted average of the function of all inputs (aka outputs),
-- in this case, both sides will be equal since the left becomes f (1*x + 0*sx) = f(x), and the right becomes 1 * f(x) + 0 * f(sx) = f(x)
jensen-w=1 : ∀ (f : ℝ → ℝ) w x rest → (1ℝ - w) ≡ 0ℝ → AllNonNeg rest → w + sumW rest ≡ 1ℝ →
  f (weightedSum (λ z → z) ((w , x) ∷ rest)) ≤ weightedSum f ((w , x) ∷ rest)
jensen-w=1 f w x rest 1-w≡0 restNonNeg sum1 =
  ℚProps.≤-reflexive (begin
    f (w * x + weightedSum (λ z → z) rest)
      ≡⟨ cong f (Eq.cong₂ _+_ (cong (_* x) w≡1) (zero-rest-val (λ z → z) rest restNonNeg rest≡0)) ⟩
    f (1ℝ * x + 0ℝ)
      ≡⟨ cong f (trans (ℚProps.+-identityʳ (1ℝ * x)) (ℚProps.*-identityˡ x)) ⟩
    f x
      ≡⟨ sym (trans (ℚProps.+-identityʳ (1ℝ * f x)) (ℚProps.*-identityˡ (f x))) ⟩
    1ℝ * f x + 0ℝ
      ≡⟨ sym (Eq.cong₂ _+_ (cong (_* f x) w≡1) (zero-rest-val f rest restNonNeg rest≡0)) ⟩
    w * f x + weightedSum f rest
      ∎)
  where
    open Eq.≡-Reasoning
    open Eq using (trans)
    w≡1 : w ≡ 1ℝ
    w≡1 = begin
      w              ≡⟨ sym (ℚProps.+-identityˡ w) ⟩
      0ℝ + w         ≡⟨ cong (_+ w) (sym 1-w≡0) ⟩
      1ℝ + (- w + w) ≡⟨ cong (1ℝ +_) (ℚProps.+-inverseˡ w) ⟩
      1ℝ + 0ℝ        ≡⟨ ℚProps.+-identityʳ 1ℝ ⟩
      1ℝ             ∎
    rest≡0 : sumW rest ≡ 0ℝ
    rest≡0 = begin
      sumW rest          ≡⟨ sym (ℚProps.+-identityˡ _) ⟩
      0ℝ + sumW rest     ≡⟨ cong (_+ sumW rest) (sym (ℚProps.+-inverseˡ w)) ⟩
      (- w + w) + sumW rest ≡⟨ ℚProps.+-assoc (- w) w (sumW rest) ⟩
      - w + (w + sumW rest) ≡⟨ cong (- w +_) sum1 ⟩
      - w + 1ℝ           ≡⟨ cong (-_ ) w≡1 ⟨≡⟩ - 1ℝ + 1ℝ ⟩
      0ℝ                 ∎
      where
        infixr 2 _⟨≡⟩_
        _⟨≡⟩_ : ∀ {a b c : ℝ} → a ≡ b → b ≡ c → a ≡ c
        _⟨≡⟩_ = trans

sumW-nonneg : ∀ {pairs} → AllNonNeg pairs → 0ℝ ≤ sumW pairs
sumW-nonneg {[]} _ = ≤-refl
sumW-nonneg {(w , _) ∷ rest} (w≥0 , restNonNeg) =
  +-mono-≤ w≥0 (sumW-nonneg restNonNeg)
-- Notice zero+zero is not even needed here because 0ℚ + 0ℚ ≡ 0ℚ computes definitionally (refl)!

------------------------------------------------------------------------
-- 4. Main Theorem: Finite Jensen's Inequality (Zero Pragmas!)
------------------------------------------------------------------------

-- Helper lemma: normalize preserves list length (proves termination without {-# TERMINATING #-})
length-normalize : ∀ c nz pairs → length (normalize c nz pairs) ≡ length pairs
length-normalize _ _ [] = refl
length-normalize c nz (_ ∷ rest) = cong suc (length-normalize c nz rest)

-- Induction on list length n so Agda sees termination automatically
jensen-len : ∀ (n : ℕ) (f : ℝ → ℝ) (pairs : List (ℝ × ℝ))
           → length pairs ≡ n
           → IsConvex f
           → AllNonNeg pairs
           → sumW pairs ≡ 1ℝ
           → f (weightedSum (λ z → z) pairs) ≤ weightedSum f pairs
jensen-len _ f [] _ conv nonneg sum1 = ⊥-elim (0≢1 sum1)
-- contradiction
jensen-len (suc n) f ((w , x) ∷ rest) lenEq conv (w≥0 , restNonNeg) sum1 with decEq (1ℝ - w) 0ℝ
-- proof that f is convex
... | yes 1-w≡0 = jensen-w=1 f w x rest 1-w≡0 restNonNeg sum1
... | no  1-w≢0 =
  let
    s≥0  = sumW-nonneg restNonNeg
    w≤1  = weight-bound w≥0 s≥0 sum1
    1-w≥0 = 1-w-nonneg w≤1
    normalizedRest = normalize (1ℝ - w) 1-w≢0 rest
    normLen : length normalizedRest ≡ n
    normLen = Eq.trans (length-normalize (1ℝ - w) 1-w≢0 rest) (Eq.cong pred lenEq)

    eq1   = cong f (split-point 1-w≢0)
    step2 = conv x (weightedSum (λ z → z) normalizedRest) w w≥0 w≤1
    ih    = jensen-len n f normalizedRest normLen conv (norm-nonneg 1-w≢0 1-w≥0 restNonNeg) (norm-sum-1 sum1 1-w≢0)
    step3 = +-mono-≤ ≤-refl (*-mono-≤ 1-w≥0 ih)
    eq4   = split-val 1-w≢0
  in
    subst₂ _≤_ (sym eq1) eq4 (≤-trans step2 step3)
  where
    pred : ℕ → ℕ
    pred zero = zero
    pred (suc m) = m

-- Your exact original top-level theorem signature!
jensen : ∀ (f : ℝ → ℝ) (pairs : List (ℝ × ℝ))
        → IsConvex f
        → AllNonNeg pairs
        → sumW pairs ≡ 1ℝ
        → f (weightedSum (λ z → z) pairs) ≤ weightedSum f pairs
jensen f pairs = jensen-len (length pairs) f pairs refl

-- greater number = stronger (pemdas), grouped first

------------------------------------------------------------------------
-- 2. Definitions
------------------------------------------------------------------------

IsConvex : (ℝ → ℝ) → Set
IsConvex f = ∀ (x y t : ℝ) → 0ℝ ≤ t → t ≤ 1ℝ →
  f (t * x + (1ℝ - t) * y) ≤ t * f x + (1ℝ - t) * f y
-- defines a convex function f
-- t represents the weight (proportion of x and y) between 0 and 1
-- the first part f(t * x + (1𝐑 - t) * y) stands for the weighted average of x and y (point b/w x and y)
-- the second part t * f x + (1𝐑 - t) * f y stands for the weighted average of the function values

AllNonNeg : List (ℝ × ℝ) → Set
AllNonNeg [] = ⊤
AllNonNeg ((w , _) ∷ rest) = (0ℝ ≤ w) × AllNonNeg rest
-- represents a set with pairs
-- the first number of the pair must be non negative (most likely will represent the weighted value) 
-- the second number may be negative (probably the input x value)
-- final part of the list should end with [] to show there's no more items in the list
-- recursive call at the end to check the other pairs 
-- ∷ means "followed by the rest of the list"

sumW : List (ℝ × ℝ) → ℝ
sumW [] = 0ℝ
sumW ((w , _) ∷ rest) = w + sumW rest
-- adds the 1st number of each pair
-- sum W [] = 0 means sum of an empty list = zero
-- sum of Weights (?)

weightedSum : (ℝ → ℝ) → List (ℝ × ℝ) → ℝ
weightedSum g [] = 0ℝ
weightedSum g ((w , x) ∷ rest) = w * g x + weightedSum g rest
-- weighted sum of outputs
-- takes weight * output, adds all of them up
-- if weighted sum = 1, it's a weighted average

normalize : (c : ℝ) → c ≢ 0ℝ → List (ℝ × ℝ) → List (ℝ × ℝ)
normalize c cNonZero [] = []
normalize c cNonZero ((w , x) ∷ rest) = ((w / c) , x) ∷ normalize c cNonZero rest
-- normalize: divide by c
-- normalize empty list, remains empty
-- divide by c only on first value (weight), keep the input value
-- this allows the weighted sum to become a weighted average (= 1)

------------------------------------------------------------------------
-- 3. Algebraic & Order Helper Lemmas
------------------------------------------------------------------------

0≢1 : 0ℝ ≢ 1ℝ
0≢1 ()

*-mono-≤ : ∀ {a b c} → 0ℝ ≤ c → a ≤ b → (c * a) ≤ (c * b)
*-mono-≤ c≥0 a≤b = ℚProps.*-monoʳ-≤-nonNeg _ c≥0 a≤b

1-w-nonneg : ∀ {w} → w ≤ 1ℝ → 0ℝ ≤ (1ℝ - w)
1-w-nonneg {w} w≤1 = ℚProps.≤-trans (ℚProps.≤-reflexive (sym (ℚProps.+-inverseʳ w)))
                       (ℚProps.+-monoˡ-≤ (- w) w≤1)

weight-bound : ∀ {w s} → 0ℝ ≤ w → 0ℝ ≤ s → w + s ≡ 1ℝ → w ≤ 1ℝ
weight-bound {w} {s} _ s≥0 w+s≡1 =
  subst (w ≤_) w+s≡1 (subst (_≤ w + s) (ℚProps.+-identityʳ w) (ℚProps.+-monoʳ-≤ w s≥0))

-- Helper: reciprocal of a positive number is non-negative (proven directly without version-specific lemma names)
1/-nonneg : ∀ {c} → (nz : c ≢ 0ℝ) → 0ℝ ≤ c → 0ℝ ≤ (1/ c)
1/-nonneg {c} nz c≥0 with ℚProps.≤-total 0ℝ (1/ c)
... | Data.Sum.inj₁ 0≤1/c = 0≤1/c
... | Data.Sum.inj₂ 1/c≤0 = ⊥-elim (1≰0 1≤0)
  where
    1≰0 : ¬ (1ℝ ≤ 0ℝ)
    1≰0 ()

    1≤0 : 1ℝ ≤ 0ℝ
    1≤0 = subst₂ _≤_ (ℚProps.*-inverseʳ nz) (ℚProps.*-zeroʳ c) (*-mono-≤ c≥0 1/c≤0)

-- Proven: normalizing by a nonnegative will give you a nonnegative
norm-nonneg : ∀ {w rest} (nonzero : (1ℝ - w) ≢ 0ℝ) → 0ℝ ≤ (1ℝ - w) → AllNonNeg rest → AllNonNeg (normalize (1ℝ - w) nonzero rest)
norm-nonneg {rest = []} _ _ tt = tt
norm-nonneg {w} {rest = (wi , _) ∷ xs} nonzero 1-w≥0 (wi≥0 , xsNonNeg) =
  (*-mono-≤ wi≥0 (1/-nonneg nonzero 1-w≥0) , norm-nonneg nonzero 1-w≥0 xsNonNeg)

-- Helper: c * (a * (1/ c)) ≡ a
mul-div-cancel : ∀ (c a : ℝ) → (nz : c ≢ 0ℝ) → c * (a * (ℚ.1/ c)) ≡ a
mul-div-cancel c a nz = begin
  c * (a * (1/ c))   ≡⟨ sym (ℚProps.*-assoc c a (1/ c)) ⟩
  (c * a) * (1/ c)   ≡⟨ cong (_* (1/ c)) (ℚProps.*-comm c a) ⟩
  a * 1ℝ               ≡⟨ ℚProps.*-identityʳ a ⟩
  a                    ∎
  where open Eq.≡-Reasoning

-- Helper: (1 - w) * sumW (normalize (1 - w) nz rest) ≡ sumW rest
sumW-norm-scale : ∀ {w rest} (nz : (1ℝ - w) ≢ 0ℝ) →
  (1ℝ - w) * sumW (normalize (1ℝ - w) nz rest) ≡ sumW rest
sumW-norm-scale {rest = []} _ = ℚProps.*-zeroʳ _
sumW-norm-scale {w} {rest = (wi , _) ∷ xs} nz = begin
  (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) + sumW (normalize (1ℝ - w) nz xs))
    ≡⟨ ℚProps.*-distribˡ-+ (1ℝ - w) _ _ ⟩
  (1ℝ - w) * (wi * (ℚ.1/ (1ℝ - w))) + (1ℝ - w) * sumW (normalize (1ℝ - w) nz xs)
    ≡⟨ Eq.cong₂ _+_ (mul-div-cancel (1ℝ - w) wi nz) (sumW-norm-scale nz) ⟩
  wi + sumW xs
    ∎
  where open Eq.≡-Reasoning

-- Proven: normalizing by remaining weights after first weight will result in a sum of weights of 1
norm-sum-1 : ∀ {w rest} → w + sumW rest ≡ 1ℝ → (nonzero : (1ℝ - w) ≢ 0ℝ) → sumW (normalize (1ℝ - w) nonzero rest) ≡ 1ℝ
norm-sum-1 {w} {rest} sum1 nz = begin
  sumW (normalize (1ℝ - w) nz rest)
    ≡⟨ sym (ℚProps.*-identityˡ _) ⟩
  1ℝ * sumW (normalize (1ℝ - w) nz rest)
    ≡⟨ cong (_* sumW (normalize (1ℝ - w) nz rest)) (sym (ℚProps.*-inverseˡ nz)) ⟩
  ((ℚ.1/ (1ℝ - w)) * (1ℝ - w)) * sumW (normalize (1ℝ - w) nz rest)
    ≡⟨ ℚProps.*-assoc (ℚ.1/ (1ℝ - w)) (1ℝ - w) _ ⟩
  (ℚ.1/ (1ℝ - w)) * ((1ℝ - w) * sumW (normalize (1ℝ - w) nz rest))
    ≡⟨ cong ((ℚ.1/ (1ℝ - w)) *_) (sumW-norm-scale nz) ⟩
  (ℚ.1/ (1ℝ - w)) * sumW rest
    ≡⟨ cong ((ℚ.1/ (1ℝ - w)) *_) rest≡1-w ⟩
  (ℚ.1/ (1ℝ - w)) * (1ℝ - w)
    ≡⟨ ℚProps.*-inverseˡ nz ⟩
  1ℝ
    ∎
  where
    open Eq.≡-Reasoning
    rest≡1-w : sumW rest ≡ 1ℝ - w
    rest≡1-w = begin
      sumW rest              ≡⟨ sym (ℚProps.+-identityˡ _) ⟩
      0ℝ + sumW rest         ≡⟨ cong (_+ sumW rest) (sym (ℚProps.+-inverseˡ w)) ⟩
      (- w + w) + sumW rest  ≡⟨ ℚProps.+-assoc (- w) w (sumW rest) ⟩
      - w + (w + sumW rest)  ≡⟨ cong (- w +_) sum1 ⟩
      - w + 1ℝ               ≡⟨ ℚProps.+-comm (- w) 1ℝ ⟩
      1ℝ - w                 ∎

-- General scaling lemma for weightedSum of any function g:
-- (1 - w) * weightedSum g (normalize (1 - w) nz rest) ≡ weightedSum g rest
weightedSum-norm-scale : ∀ {g w rest} (nz : (1ℝ - w) ≢ 0ℝ) →
  (1ℝ - w) * weightedSum g (normalize (1ℝ - w) nz rest) ≡ weightedSum g rest
weightedSum-norm-scale {rest = []} _ = ℚProps.*-zeroʳ _
weightedSum-norm-scale {g} {w} {rest = (wi , xi) ∷ xs} nz = begin
  (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi + weightedSum g (normalize (1ℝ - w) nz xs))
    ≡⟨ ℚProps.*-distribˡ-+ (1ℝ - w) _ _ ⟩
  (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi) + (1ℝ - w) * weightedSum g (normalize (1ℝ - w) nz xs)
    ≡⟨ Eq.cong₂ _+_ term1 (weightedSum-norm-scale nz) ⟩
  wi * g xi + weightedSum g xs
    ∎
  where
    open Eq.≡-Reasoning
    term1 : (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi) ≡ wi * g xi
    term1 = begin
      (1ℝ - w) * ((wi * (ℚ.1/ (1ℝ - w))) * g xi)
        ≡⟨ sym (ℚProps.*-assoc (1ℝ - w) (wi * (ℚ.1/ (1ℝ - w))) (g xi)) ⟩
      ((1ℝ - w) * (wi * (ℚ.1/ (1ℝ - w)))) * g xi
        ≡⟨ cong (_* g xi) (mul-div-cancel (1ℝ - w) wi nz) ⟩
      wi * g xi
        ∎

-- Proven: multiply back 1-w to get its original contribution back after normalizing (inputs)
split-point : ∀ {w x rest} (nonzero : (1ℝ - w) ≢ 0ℝ) →
  weightedSum (λ z → z) ((w , x) ∷ rest) ≡ w * x + (1ℝ - w) * weightedSum (λ z → z) (normalize (1ℝ - w) nonzero rest)
split-point nz = cong (_ +_) (sym (weightedSum-norm-scale nz))

-- Proven: multiply back 1-w to get its original contribution back after normalizing (outputs)
split-val : ∀ {f w x rest} (nonzero : (1ℝ - w) ≢ 0ℝ) →
  w * f x + (1ℝ - w) * weightedSum f (normalize (1ℝ - w) nonzero rest) ≡ weightedSum f ((w , x) ∷ rest)
split-val nz = cong (_ +_) (weightedSum-norm-scale nz)

-- Helper: if all remaining weights are non-negative and sum to 0, every weighted term is 0
zero-rest-val : ∀ (g : ℝ → ℝ) rest → AllNonNeg rest → sumW rest ≡ 0ℝ → weightedSum g rest ≡ 0ℝ
zero-rest-val g [] _ _ = refl
zero-rest-val g ((wi , xi) ∷ xs) (wi≥0 , xsNonNeg) sum≡0 =
  let
    xs≥0 : 0ℝ ≤ sumW xs
    xs≥0 = sumW-nonneg xsNonNeg
    wi≤0 : wi ≤ 0ℝ
    wi≤0 = subst (wi ≤_) sum≡0 (subst (_≤ wi + sumW xs) (ℚProps.+-identityʳ wi) (ℚProps.+-monoʳ-≤ wi xs≥0))
    wi≡0 : wi ≡ 0ℝ
    wi≡0 = ℚProps.≤-antisym wi≤0 wi≥0
    xs≡0 : sumW xs ≡ 0ℝ
    xs≡0 = begin
      sumW xs         ≡⟨ sym (ℚProps.+-identityˡ _) ⟩
      0ℝ + sumW xs    ≡⟨ cong (_+ sumW xs) (sym wi≡0) ⟩
      wi + sumW xs    ≡⟨ sum≡0 ⟩
      0ℝ              ∎
  in begin
    wi * g xi + weightedSum g xs  ≡⟨ Eq.cong₂ _+_ (cong (_* g xi) wi≡0) (zero-rest-val g xs xsNonNeg xs≡0) ⟩
    0ℝ * g xi + 0ℝ               ≡⟨ cong (_+ 0ℝ) (ℚProps.*-zeroˡ (g xi)) ⟩
    0ℝ + 0ℝ                      ≡⟨ refl ⟩
    0ℝ                           ∎
  where
    open Eq.≡-Reasoning
    sumW-nonneg : ∀ {pairs} → AllNonNeg pairs → 0ℝ ≤ sumW pairs
    sumW-nonneg {[]} _ = ≤-refl
    sumW-nonneg {(wj , _) ∷ ys} (wj≥0 , ysNonNeg) =
      +-mono-≤ wj≥0 (sumW-nonneg ysNonNeg)

-- Proven Base case when w = 1 (all remaining weights are 0)
-- says the function of the weighted average input ≤ the weighted average of the function of all inputs (aka outputs),
-- in this case, both sides will be equal since the left becomes f (1*x + 0*sx) = f(x), and the right becomes 1 * f(x) + 0 * f(sx) = f(x)
jensen-w=1 : ∀ (f : ℝ → ℝ) w x rest → (1ℝ - w) ≡ 0ℝ → AllNonNeg rest → w + sumW rest ≡ 1ℝ →
  f (weightedSum (λ z → z) ((w , x) ∷ rest)) ≤ weightedSum f ((w , x) ∷ rest)
jensen-w=1 f w x rest 1-w≡0 restNonNeg sum1 =
  ℚProps.≤-reflexive (begin
    f (w * x + weightedSum (λ z → z) rest)
      ≡⟨ cong f (Eq.cong₂ _+_ (cong (_* x) w≡1) (zero-rest-val (λ z → z) rest restNonNeg rest≡0)) ⟩
    f (1ℝ * x + 0ℝ)
      ≡⟨ cong f (trans (ℚProps.+-identityʳ (1ℝ * x)) (ℚProps.*-identityˡ x)) ⟩
    f x
      ≡⟨ sym (trans (ℚProps.+-identityʳ (1ℝ * f x)) (ℚProps.*-identityˡ (f x))) ⟩
    1ℝ * f x + 0ℝ
      ≡⟨ sym (Eq.cong₂ _+_ (cong (_* f x) w≡1) (zero-rest-val f rest restNonNeg rest≡0)) ⟩
    w * f x + weightedSum f rest
      ∎)
  where
    open Eq.≡-Reasoning
    open Eq using (trans)
    w≡1 : w ≡ 1ℝ
    w≡1 = begin
      w              ≡⟨ sym (ℚProps.+-identityˡ w) ⟩
      0ℝ + w         ≡⟨ cong (_+ w) (sym 1-w≡0) ⟩
      1ℝ + (- w + w) ≡⟨ cong (1ℝ +_) (ℚProps.+-inverseˡ w) ⟩
      1ℝ + 0ℝ        ≡⟨ ℚProps.+-identityʳ 1ℝ ⟩
      1ℝ             ∎
    rest≡0 : sumW rest ≡ 0ℝ
    rest≡0 = begin
      sumW rest          ≡⟨ sym (ℚProps.+-identityˡ _) ⟩
      0ℝ + sumW rest     ≡⟨ cong (_+ sumW rest) (sym (ℚProps.+-inverseˡ w)) ⟩
      (- w + w) + sumW rest ≡⟨ ℚProps.+-assoc (- w) w (sumW rest) ⟩
      - w + (w + sumW rest) ≡⟨ cong (- w +_) sum1 ⟩
      - w + 1ℝ           ≡⟨ cong (-_ ) w≡1 ⟨≡⟩ - 1ℝ + 1ℝ ⟩
      0ℝ                 ∎
      where
        infixr 2 _⟨≡⟩_
        _⟨≡⟩_ : ∀ {a b c : ℝ} → a ≡ b → b ≡ c → a ≡ c
        _⟨≡⟩_ = trans

sumW-nonneg : ∀ {pairs} → AllNonNeg pairs → 0ℝ ≤ sumW pairs
sumW-nonneg {[]} _ = ≤-refl
sumW-nonneg {(w , _) ∷ rest} (w≥0 , restNonNeg) =
  +-mono-≤ w≥0 (sumW-nonneg restNonNeg)
-- Notice zero+zero is not even needed here because 0ℚ + 0ℚ ≡ 0ℚ computes definitionally (refl)!

------------------------------------------------------------------------
-- 4. Main Theorem: Finite Jensen's Inequality (Zero Pragmas!)
------------------------------------------------------------------------

-- Helper lemma: normalize preserves list length (proves termination without {-# TERMINATING #-})
length-normalize : ∀ c nz pairs → length (normalize c nz pairs) ≡ length pairs
length-normalize _ _ [] = refl
length-normalize c nz (_ ∷ rest) = cong suc (length-normalize c nz rest)

-- Induction on list length n so Agda sees termination automatically
jensen-len : ∀ (n : ℕ) (f : ℝ → ℝ) (pairs : List (ℝ × ℝ))
           → length pairs ≡ n
           → IsConvex f
           → AllNonNeg pairs
           → sumW pairs ≡ 1ℝ
           → f (weightedSum (λ z → z) pairs) ≤ weightedSum f pairs
jensen-len _ f [] _ conv nonneg sum1 = ⊥-elim (0≢1 sum1)
-- contradiction
jensen-len (suc n) f ((w , x) ∷ rest) lenEq conv (w≥0 , restNonNeg) sum1 with decEq (1ℝ - w) 0ℝ
-- proof that f is convex
... | yes 1-w≡0 = jensen-w=1 f w x rest 1-w≡0 restNonNeg sum1
... | no  1-w≢0 =
  let
    s≥0  = sumW-nonneg restNonNeg
    w≤1  = weight-bound w≥0 s≥0 sum1
    1-w≥0 = 1-w-nonneg w≤1
    normalizedRest = normalize (1ℝ - w) 1-w≢0 rest
    normLen : length normalizedRest ≡ n
    normLen = Eq.trans (length-normalize (1ℝ - w) 1-w≢0 rest) (Eq.cong pred lenEq)

    eq1   = cong f (split-point 1-w≢0)
    step2 = conv x (weightedSum (λ z → z) normalizedRest) w w≥0 w≤1
    ih    = jensen-len n f normalizedRest normLen conv (norm-nonneg 1-w≢0 1-w≥0 restNonNeg) (norm-sum-1 sum1 1-w≢0)
    step3 = +-mono-≤ ≤-refl (*-mono-≤ 1-w≥0 ih)
    eq4   = split-val 1-w≢0
  in
    subst₂ _≤_ (sym eq1) eq4 (≤-trans step2 step3)
  where
    pred : ℕ → ℕ
    pred zero = zero
    pred (suc m) = m

-- Your exact original top-level theorem signature!
jensen : ∀ (f : ℝ → ℝ) (pairs : List (ℝ × ℝ))
        → IsConvex f
        → AllNonNeg pairs
        → sumW pairs ≡ 1ℝ
        → f (weightedSum (λ z → z) pairs) ≤ weightedSum f pairs
jensen f pairs = jensen-len (length pairs) f pairs refl