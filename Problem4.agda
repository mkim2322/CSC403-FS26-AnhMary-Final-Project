-- Compiler flags:
--   --safe       reject unsafe features such as postulates.
--   --without-K  avoid K-style reasoning about identity proofs.
{-# OPTIONS --safe --without-K #-}

-- Goal: for positive values a, b, c satisfying
--       a + b + c = a * b * c,
-- prove
--       1/√(1+a²) + 1/√(1+b²) + 1/√(1+c²) ≤ 3/2.
--
-- The file uses an abstract ordered field rather than hard-coding real
-- numbers. JensenTwo.agda must be beside this file for the import below.

module Problem4 where

-- Import propositional equality and the equality-reasoning operations.
-- refl proves x ≡ x; sym reverses equality; trans joins equalities;
-- cong applies a function; cong₂ applies a binary function to two equalities.
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

-- Enables begin ... ≡⟨ proof ⟩ ... ∎ notation.
open ≡-Reasoning

-- Import the OrderedStructure record and Jensen proof from JensenTwo.
open import JensenTwo

------------------------------------------------------------------------
-- PART 1.  The abstract number system
--
-- OrderedField is an interface: any concrete type can instantiate it only
-- if it supplies all of the operations and proof fields below.

record OrderedField : Set₁ where
  -- Operator precedence and associativity.
  infix  4 _≤_ _<_     -- < and ≤ are comparison operators.
  infixl 6 _+_         -- Addition is left-associative.
  infixl 7 _*_         -- Multiplication is left-associative and binds more tightly.

  field
    -- F is the set/type of all algebraic elements used in this proof.
    F : Set

    -- Distinguished elements for zero, one, and one half.
    0# 1# half : F

    -- Addition and multiplication close over F.
    _+_ _*_ : F → F → F

    -- Unary additive inverse and positive-value multiplicative inverse.
    -_ inv : F → F

    -- Strict and non-strict order relations.
    _≤_ _<_ : F → F → Set

    -- Commutative-ring laws.
    -- Addition commutes: a+b = b+a.
    +-comm      : ∀ a b → a + b ≡ b + a
    -- Addition is associative, so grouping can change.
    +-assoc     : ∀ a b c → (a + b) + c ≡ a + (b + c)
    -- Adding zero on the right leaves a unchanged.
    +-identityʳ : ∀ a → a + 0# ≡ a
    -- Adding the additive inverse of a gives zero.
    +-inverseʳ  : ∀ a → a + (- a) ≡ 0#
    -- Multiplication commutes.
    *-comm      : ∀ a b → a * b ≡ b * a
    -- Multiplication is associative.
    *-assoc     : ∀ a b c → (a * b) * c ≡ a * (b * c)
    -- Multiplication by one on the right leaves a unchanged.
    *-identityʳ : ∀ a → a * 1# ≡ a
    -- Multiplication distributes over addition from the left.
    distribˡ    : ∀ a b c → a * (b + c) ≡ a * b + a * c
    -- Half plus half equals one.
    half-add    : half + half ≡ 1#

    -- Field law used for strictly positive elements.
    inv-invʳ : ∀ {a} → 0# < a → a * inv a ≡ 1#

    -- Order laws needed by the inequality arguments.
    -- Reflexivity and transitivity make ≤ a partial order.
    ≤-refl      : ∀ {x} → x ≤ x
    ≤-trans     : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    -- Adding corresponding ordered pairs preserves the order.
    +-mono      : ∀ {x y u v} → x ≤ y → u ≤ v → x + u ≤ y + v
    -- Multiplying a nonnegative t preserves an inequality.
    *-mono      : ∀ {t x y} → 0# ≤ t → x ≤ y → t * x ≤ t * y
    -- The same left term can be canceled in an addition inequality.
    +-cancelˡ-≤ : ∀ {a b c} → a + b ≤ a + c → b ≤ c
    -- Strict positivity implies non-strict order.
    <⇒≤         : ∀ {a b} → a < b → a ≤ b
    -- The sum of two positive values is positive.
    +-pos       : ∀ {a b} → 0# < a → 0# < b → 0# < a + b
    -- The inverse of a positive value is positive.
    inv-pos     : ∀ {a} → 0# < a → 0# < inv a
    -- Half is strictly positive.
    half-pos    : 0# < half
    -- Products of nonnegative values are nonnegative.
    *-nonneg    : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a * b
    -- Every square is nonnegative.
    sq-nonneg   : ∀ a → 0# ≤ a * a
    -- If y is nonnegative, comparing squares implies comparing bases.
    sq-reflects-≤ : ∀ {x y} → 0# ≤ y → x * x ≤ y * y → x ≤ y

------------------------------------------------------------------------
-- PART 2.  Everything else, for one fixed ordered field 𝔽
-- The parameter 𝔽 supplies one concrete value of OrderedField.  All
-- definitions in this module reuse the operations and proofs from 𝔽.

module Main (𝔽 : OrderedField) where
  -- Bring F, 0#, 1#, half, +, *, ≤, and all field proofs into scope.
  open OrderedField 𝔽

  ----------------------------------------------------------------------
  -- 2.1  Small algebra and order toolkit
  -- Derive left identities from the supplied right identities.
  +-identityˡ : ∀ a → 0# + a ≡ a
  +-identityˡ a = trans (+-comm 0# a) (+-identityʳ a)

  *-identityˡ : ∀ a → 1# * a ≡ a
  *-identityˡ a = trans (*-comm 1# a) (*-identityʳ a)

  -- Distribute a right factor: (b + c) * a = b * a + c * a.
  distribʳ : ∀ a b c → (b + c) * a ≡ b * a + c * a
  distribʳ a b c =
    trans (*-comm (b + c) a)
      (trans (distribˡ a b c) (cong₂ _+_ (*-comm a b) (*-comm a c)))

  -- Swap the first two terms without moving the final c.
  +-swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  +-swap a b c =
    trans (sym (+-assoc a b c))
      (trans (cong (λ w → w + c) (+-comm a b)) (+-assoc b a c))

  -- Reassociate two sums of pairs: (a+b)+(c+d) = (a+c)+(b+d).
  +-4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  +-4 a b c d =
    trans (+-assoc a b (c + d))
      (trans (cong (λ w → a + w) (+-swap b c d)) (sym (+-assoc a c (b + d))))

  -- Swap the first two factors inside nested multiplication.
  *-swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  *-swap a b c =
    trans (sym (*-assoc a b c))
      (trans (cong (λ w → w * c) (*-comm a b)) (*-assoc b a c))

  -- Reassociate two products of pairs: (a*b)*(c*d) = (a*c)*(b*d).
  *-4 : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
  *-4 a b c d =
    trans (*-assoc a b (c * d))
      (trans (cong (λ w → a * w) (*-swap b c d)) (sym (*-assoc a c (b * d))))

  -- Replace an equal left/right side inside an existing inequality.
  ≤-respˡ : ∀ {a b c} → a ≡ b → b ≤ c → a ≤ c
  ≤-respˡ refl p = p

  ≤-respʳ : ∀ {a b c} → b ≡ c → a ≤ b → a ≤ c
  ≤-respʳ refl p = p

  -- Cancel the same right-hand term c from an addition inequality.
  +-cancelʳ-≤ : ∀ {a b c} → a + c ≤ b + c → a ≤ b
  +-cancelʳ-≤ {a} {b} {c} p =
    +-cancelˡ-≤ (≤-respˡ (+-comm c a) (≤-respʳ (+-comm b c) p))

  ----------------------------------------------------------------------
  -- 2.2  Square identities
  -- Expand (x + y)² = x² + y² + xy + xy.
  -- The two xy copies are kept separate because the later algebra needs
  -- a ring-level proof rather than a numeric simplification.
  sq-exp : ∀ x y → (x + y) * (x + y) ≡ (x * x + y * y) + (x * y + x * y)
  sq-exp x y =
    begin
      (x + y) * (x + y)
    ≡⟨ distribˡ (x + y) x y ⟩
      (x + y) * x + (x + y) * y
    ≡⟨ cong₂ _+_ (distribʳ x x y) (distribʳ y x y) ⟩
      (x * x + y * x) + (x * y + y * y)
    ≡⟨ cong (λ w → (x * x + w) + (x * y + y * y)) (*-comm y x) ⟩
      (x * x + x * y) + (x * y + y * y)
    ≡⟨ +-assoc (x * x) (x * y) (x * y + y * y) ⟩
      x * x + (x * y + (x * y + y * y))
    ≡⟨ cong (λ w → x * x + (x * y + w)) (+-comm (x * y) (y * y)) ⟩
      x * x + (x * y + (y * y + x * y))
    ≡⟨ cong (λ w → x * x + w) (+-swap (x * y) (y * y) (x * y)) ⟩
      x * x + (y * y + (x * y + x * y))
    ≡⟨ sym (+-assoc (x * x) (y * y) (x * y + x * y)) ⟩
      (x * x + y * y) + (x * y + x * y)
    ∎

  -- Express (x + x)² as four copies of x².
  dbl-sq : ∀ x → (x + x) * (x + x) ≡ (x * x + x * x) + (x * x + x * x)
  dbl-sq x = trans (distribˡ (x + x) x x)
               (cong₂ _+_ (distribʳ x x x) (distribʳ x x x))

  -- Since half + half = 1, two half-weighted copies give x.
  dbl-h : ∀ x → half * x + half * x ≡ x
  dbl-h x = trans (sym (distribʳ x half half))
              (trans (cong (λ w → w * x) half-add) (*-identityˡ x))

  -- Doubling the equal mixture ½x + ½y gives x + y.
  dbl-mix : ∀ x y → (half * x + half * y) + (half * x + half * y) ≡ x + y
  dbl-mix x y = trans (+-4 (half * x) (half * y) (half * x) (half * y))
                  (cong₂ _+_ (dbl-h x) (dbl-h y))

  -- A small rearrangement identity used by diff-sq.
  aux : ∀ X Y → Y + ((X + X) + Y) ≡ (X + Y) + (X + Y)
  aux X Y =
    begin
      Y + ((X + X) + Y)
    ≡⟨ cong (λ w → Y + w) (+-comm (X + X) Y) ⟩
      Y + (Y + (X + X))
    ≡⟨ sym (+-assoc Y Y (X + X)) ⟩
      (Y + Y) + (X + X)
    ≡⟨ +-comm (Y + Y) (X + X) ⟩
      (X + X) + (Y + Y)
    ≡⟨ +-4 X X Y Y ⟩
      (X + Y) + (X + Y)
    ∎

  -- Relate (z+y)²+y² to z² and two copies of (z+y)y.
  diff-sq : ∀ z y → (z + y) * (z + y) + y * y
                  ≡ z * z + ((z + y) * y + (z + y) * y)
  diff-sq z y =
    begin
      (z + y) * (z + y) + y * y
    ≡⟨ cong (λ w → w + y * y) (sq-exp z y) ⟩
      ((z * z + y * y) + (z * y + z * y)) + y * y
    ≡⟨ +-assoc (z * z + y * y) (z * y + z * y) (y * y) ⟩
      (z * z + y * y) + ((z * y + z * y) + y * y)
    ≡⟨ +-assoc (z * z) (y * y) ((z * y + z * y) + y * y) ⟩
      z * z + (y * y + ((z * y + z * y) + y * y))
    ≡⟨ cong (λ w → z * z + w) (aux (z * y) (y * y)) ⟩
      z * z + ((z * y + y * y) + (z * y + y * y))
    ≡⟨ cong (λ w → z * z + (w + w)) (sym (distribʳ y z y)) ⟩
      z * z + ((z + y) * y + (z + y) * y)
    ∎

  -- Prove 2xy ≤ x² + y² as a consequence of 0 ≤ (x - y)².
  -- z represents x - y, and zy is the algebraic proof z + y = x.
  two-xy : ∀ x y → x * y + x * y ≤ x * x + y * y
  two-xy x y =
    ≤-respʳ (sym id)
      (≤-respˡ (sym (+-identityˡ (x * y + x * y)))
        (+-mono (sq-nonneg z) ≤-refl))
    where
      z : F
      z = x + (- y)

      zy : z + y ≡ x
      zy =
        begin
          (x + (- y)) + y
        ≡⟨ +-assoc x (- y) y ⟩
          x + ((- y) + y)
        ≡⟨ cong (λ w → x + w) (+-comm (- y) y) ⟩
          x + (y + (- y))
        ≡⟨ cong (λ w → x + w) (+-inverseʳ y) ⟩
          x + 0#
        ≡⟨ +-identityʳ x ⟩
          x
        ∎

      id : x * x + y * y ≡ z * z + (x * y + x * y)
      id = trans (cong (λ w → w * w + y * y) (sym zy))
             (trans (diff-sq z y)
                    (cong (λ w → z * z + (w * y + w * y)) zy))

  ----------------------------------------------------------------------
  -- 2.3  Plug into the Jensen development from JensenTwo.agda
  -- Adapt the abstract OrderedField to OrderedStructure.  The unused
  -- algebraic fields are not needed for Jensen's binary-mixture theorem.
  S : OrderedStructure
  S = record
    { Carrier = F
    ; _≤_     = _≤_
    ; 0#      = 0#
    ; 1#      = 1#
    ; _+_     = _+_
    ; _*_     = _*_
    ; ≤-refl  = ≤-refl
    ; ≤-trans = ≤-trans
    ; +-mono  = +-mono
    ; *-mono  = *-mono
    }

  open Jensen S

  -- Prove that x ↦ x² is convex in this abstract ordered field.
  -- The first inequality, step, combines 2xm ≤ x²+m² and 2ym ≤ y²+m².
  sq-convex : Convex (λ x → x * x)
  sq-convex t s x y 0≤t 0≤s ts1 =
    +-cancelʳ-≤ (≤-respʳ rhs-eq (≤-respˡ (sym lhs-eq) step))
    where
      -- m is the convex combination t*x + s*y.
      m : F
      m = t * x + s * y

      -- For each branch, multiply the 2xy inequality by the nonnegative weight.
      step : (t * (x * m + x * m)) + (s * (y * m + y * m))
           ≤ (t * (x * x + m * m)) + (s * (y * y + m * m))
      step = +-mono (*-mono 0≤t (two-xy x m)) (*-mono 0≤s (two-xy y m))

      -- Rewrite m*m as t*(x*m) + s*(y*m).
      Lm : m * m ≡ t * (x * m) + s * (y * m)
      Lm = trans (distribʳ m (t * x) (s * y))
                 (cong₂ _+_ (*-assoc t x m) (*-assoc s y m))

      -- Show that the left weighted sum in "step" doubles to m*m + m*m.
      lhs-eq : (t * (x * m + x * m)) + (s * (y * m + y * m)) ≡ m * m + m * m
      lhs-eq =
        begin
          (t * (x * m + x * m)) + (s * (y * m + y * m))
        ≡⟨ cong₂ _+_ (distribˡ t (x * m) (x * m)) (distribˡ s (y * m) (y * m)) ⟩
          (t * (x * m) + t * (x * m)) + (s * (y * m) + s * (y * m))
        ≡⟨ +-4 (t * (x * m)) (t * (x * m)) (s * (y * m)) (s * (y * m)) ⟩
          (t * (x * m) + s * (y * m)) + (t * (x * m) + s * (y * m))
        ≡⟨ cong₂ _+_ (sym Lm) (sym Lm) ⟩
          m * m + m * m
        ∎

      -- Show that the right weighted sum in "step" equals
      -- (t*x² + s*y²) + m², using t+s = 1.
      rhs-eq : (t * (x * x + m * m)) + (s * (y * y + m * m))
             ≡ (t * (x * x) + s * (y * y)) + m * m
      rhs-eq =
        begin
          (t * (x * x + m * m)) + (s * (y * y + m * m))
        ≡⟨ cong₂ _+_ (distribˡ t (x * x) (m * m)) (distribˡ s (y * y) (m * m)) ⟩
          (t * (x * x) + t * (m * m)) + (s * (y * y) + s * (m * m))
        ≡⟨ +-4 (t * (x * x)) (t * (m * m)) (s * (y * y)) (s * (m * m)) ⟩
          (t * (x * x) + s * (y * y)) + (t * (m * m) + s * (m * m))
        ≡⟨ cong (λ w → (t * (x * x) + s * (y * y)) + w)
             (trans (sym (distribʳ (m * m) t s))
               (trans (cong (λ w → w * (m * m)) ts1) (*-identityˡ (m * m)))) ⟩
          (t * (x * x) + s * (y * y)) + m * m
        ∎

  ----------------------------------------------------------------------
  -- 2.4  AM-GM for two terms, obtained from Jensen
  -- If t² = P*Q and P,Q are nonnegative, prove t+t ≤ P+Q.
  -- This proof obtains P+Q ≥ 2√(PQ) by applying x↦x² to ½P + ½Q.
  amgm : ∀ {t P Q} → 0# ≤ P → 0# ≤ Q → t * t ≡ P * Q → t + t ≤ P + Q
  amgm {t} {P} {Q} nnP nnQ tt≡PQ = sq-reflects-≤ nnPQ sq≤
    where
      -- half is positive, hence nonnegative.
      0≤h : 0# ≤ half
      0≤h = <⇒≤ half-pos

      -- P+Q is nonnegative because both P and Q are.
      nnPQ : 0# ≤ P + Q
      nnPQ = ≤-respˡ (sym (+-identityʳ 0#)) (+-mono nnP nnQ)

      -- K is the mean of P and Q. W is the mean of P² and Q².
      K W : F
      K = half * P + half * Q
      W = half * (P * P) + half * (Q * Q)

      -- Jensen's inequality for f x = x * x, on the mixture ½P + ½Q
      J : K * K ≤ W
      J = jensen (λ x → x * x) sq-convex
            (mix half half 0≤h 0≤h half-add (pure P) (pure Q))

      -- K doubled equals P+Q.
      s : P + Q ≡ K + K
      s = sym (dbl-mix P Q)

      -- W doubled equals P²+Q².
      e : W + W ≡ P * P + Q * Q
      e = dbl-mix (P * P) (Q * Q)

      -- Square K and W bounds are doubled once and then twice.
      KK2 : (K * K + K * K) ≤ (W + W)
      KK2 = +-mono J J

      KK4 : ((K * K + K * K) + (K * K + K * K)) ≤ ((W + W) + (W + W))
      KK4 = +-mono KK2 KK2

      sq≤' : (P + Q) * (P + Q) ≤ (P * P + Q * Q) + (P * P + Q * Q)
      sq≤' = ≤-respˡ (trans (cong₂ _*_ s s) (dbl-sq K))
               (≤-respʳ (cong₂ _+_ e e) KK4)

      -- Cancel P²+2PQ+Q² terms to recover 2PQ ≤ P²+Q².
      PQ≤ : (P * Q + P * Q) ≤ (P * P + Q * Q)
      PQ≤ = +-cancelˡ-≤ (≤-respˡ (sym (sq-exp P Q)) sq≤')

      -- Finally compare (t+t)² with (P+Q)², using t²=P Q.
      sq≤ : (t + t) * (t + t) ≤ (P + Q) * (P + Q)
      sq≤ = ≤-respˡ
              (trans (dbl-sq t) (cong (λ w → (w + w) + (w + w)) tt≡PQ))
              (≤-respʳ (sym (sq-exp P Q)) (+-mono PQ≤ ≤-refl))

  ----------------------------------------------------------------------
  -- 2.5  The key identity  (a+b)(a+c) = bc(1+a²)

  -- Expand (a+b)(a+c) into a((a+b)+c)+bc.
  foil : ∀ a b c → (a + b) * (a + c) ≡ a * ((a + b) + c) + b * c
  foil a b c =
    begin
      (a + b) * (a + c)
    ≡⟨ distribˡ (a + b) a c ⟩
      (a + b) * a + (a + b) * c
    ≡⟨ cong₂ _+_ (distribʳ a a b) (distribʳ c a b) ⟩
      (a * a + b * a) + (a * c + b * c)
    ≡⟨ sym (+-assoc (a * a + b * a) (a * c) (b * c)) ⟩
      ((a * a + b * a) + a * c) + b * c
    ≡⟨ cong (λ w → w + b * c) (sym inner) ⟩
      a * ((a + b) + c) + b * c
    ∎
    where
      inner : a * ((a + b) + c) ≡ (a * a + b * a) + a * c
      inner = trans (distribˡ a (a + b) c)
                (cong₂ _+_
                  (trans (distribˡ a a b) (cong (λ w → a * a + w) (*-comm a b)))
                  refl)

  -- A rearrangement identity used to replace a*(a*b*c) by bc*a².
  pw : ∀ a b c → a * ((a * b) * c) ≡ (b * c) * (a * a)
  pw a b c =
    trans (cong (λ w → a * w) (*-assoc a b c))
      (trans (sym (*-assoc a a (b * c))) (*-comm (a * a) (b * c)))

  -- Main constraint identity:
  -- (a+b)(a+c) = bc(1+a²), assuming a+b+c = abc.
  ident : ∀ a b c → (a + b) + c ≡ (a * b) * c
        → (a + b) * (a + c) ≡ (b * c) * (1# + a * a)
  ident a b c con =
    trans (foil a b c)
      (trans (cong (λ w → w + b * c) (trans (cong (λ w → a * w) con) (pw a b c)))
        (sym (trans (distribˡ (b * c) 1# (a * a))
               (trans (cong (λ w → w + (b * c) * (a * a)) (*-identityʳ (b * c)))
                      (+-comm (b * c) ((b * c) * (a * a)))))))

  -- Equality rearrangements showing that the constraint is preserved
  -- when the variables are cyclically rotated.
  rot+ : ∀ a b c → (b + c) + a ≡ (a + b) + c
  rot+ a b c = trans (+-comm (b + c) a) (sym (+-assoc a b c))

  rot* : ∀ a b c → (a * b) * c ≡ (b * c) * a
  rot* a b c = trans (*-assoc a b c) (*-comm a (b * c))

  rot-con : ∀ {a b c} → (a + b) + c ≡ (a * b) * c → (b + c) + a ≡ (b * c) * a
  rot-con {a} {b} {c} con = trans (rot+ a b c) (trans con (rot* a b c))

  ----------------------------------------------------------------------
  -- 2.6  One term:  u ≤ ½ ( b/(a+b) + c/(a+c) )   (stated for u + u)
  -- Apply AM-GM to the two positive fractions b/(a+b) and c/(a+c).
  -- hu states u²(1+a²)=1, which makes their product u².
  term-bound : ∀ {a b c u} → 0# < a → 0# < b → 0# < c
             → (a + b) + c ≡ (a * b) * c
             → (u * u) * (1# + a * a) ≡ 1#
             → u + u ≤ b * inv (a + b) + c * inv (a + c)
  term-bound {a} {b} {c} {u} pa pb pc con hu = amgm nnp nnq uu≡pq
    where
      -- a+b and a+c are positive because both summands are positive.
      pA : 0# < a + b
      pA = +-pos pa pb

      pB : 0# < a + c
      pB = +-pos pa pc

      -- Each fraction is nonnegative: numerator positive and inverse positive.
      nnp : 0# ≤ b * inv (a + b)
      nnp = *-nonneg (<⇒≤ pb) (<⇒≤ (inv-pos pA))

      nnq : 0# ≤ c * inv (a + c)
      nnq = *-nonneg (<⇒≤ pc) (<⇒≤ (inv-pos pB))

      -- e is 1+a², and N is the product of the two inverses.
      e N : F
      e = 1# + a * a
      N = inv (a + b) * inv (a + c)

      -- Rewrite (a+b)(a+c) using the constraint.
      h1 : (a + b) * (a + c) ≡ (b * c) * e
      h1 = ident a b c con

      -- Both denominators multiply to 1, by inverse-inverse laws.
      h2 : ((a + b) * (a + c)) * N ≡ 1#
      h2 = trans (*-4 (a + b) (a + c) (inv (a + b)) (inv (a + c)))
             (trans (cong₂ _*_ (inv-invʳ pA) (inv-invʳ pB)) (*-identityʳ 1#))

      -- The constraint form of the denominator also multiplies to 1.
      h3 : ((b * c) * e) * N ≡ 1#
      h3 = trans (cong (λ z → z * N) (sym h1)) h2

      -- Chain u² = product-of-fractions using hu and h3.
      uu≡pq : u * u ≡ (b * inv (a + b)) * (c * inv (a + c))
      uu≡pq =
        begin
          u * u
        ≡⟨ sym (*-identityʳ (u * u)) ⟩
          (u * u) * 1#
        ≡⟨ cong (λ z → (u * u) * z) (sym h3) ⟩
          (u * u) * (((b * c) * e) * N)
        ≡⟨ cong (λ z → (u * u) * z)
             (trans (cong (λ z → z * N) (*-comm (b * c) e))
                    (*-assoc e (b * c) N)) ⟩
          (u * u) * (e * ((b * c) * N))
        ≡⟨ sym (*-assoc (u * u) e ((b * c) * N)) ⟩
          ((u * u) * e) * ((b * c) * N)
        ≡⟨ cong (λ z → z * ((b * c) * N)) hu ⟩
          1# * ((b * c) * N)
        ≡⟨ *-identityˡ ((b * c) * N) ⟩
          (b * c) * N
        ≡⟨ *-4 b c (inv (a + b)) (inv (a + c)) ⟩
          (b * inv (a + b)) * (c * inv (a + c))
        ∎

  ----------------------------------------------------------------------
  -- 2.7  Adding the three bounds
  -- Pair complementary fractions: y/(x+y) + x/(x+y) = 1.
  pair : ∀ x y → 0# < x + y → y * inv (x + y) + x * inv (y + x) ≡ 1#
  pair x y pos =
    begin
      y * inv (x + y) + x * inv (y + x)
    ≡⟨ cong (λ w → y * inv (x + y) + x * w) (cong inv (+-comm y x)) ⟩
      y * inv (x + y) + x * inv (x + y)
    ≡⟨ sym (distribʳ (inv (x + y)) y x) ⟩
      (y + x) * inv (x + y)
    ≡⟨ cong (λ w → w * inv (x + y)) (+-comm y x) ⟩
      (x + y) * inv (x + y)
    ≡⟨ inv-invʳ pos ⟩
      1#
    ∎

  -- Rearrange six summed terms so the three complementary fraction pairs
  -- can be grouped and evaluated independently.
  regroup : ∀ X1 X2 Y1 Y2 Z1 Z2
          → ((X1 + X2) + (Y1 + Y2)) + (Z1 + Z2)
          ≡ (X1 + Y2) + ((X2 + Z1) + (Y1 + Z2))
  regroup X1 X2 Y1 Y2 Z1 Z2 =
    begin
      ((X1 + X2) + (Y1 + Y2)) + (Z1 + Z2)
    ≡⟨ cong (λ w → ((X1 + X2) + w) + (Z1 + Z2)) (+-comm Y1 Y2) ⟩
      ((X1 + X2) + (Y2 + Y1)) + (Z1 + Z2)
    ≡⟨ cong (λ w → w + (Z1 + Z2)) (+-4 X1 X2 Y2 Y1) ⟩
      ((X1 + Y2) + (X2 + Y1)) + (Z1 + Z2)
    ≡⟨ +-assoc (X1 + Y2) (X2 + Y1) (Z1 + Z2) ⟩
      (X1 + Y2) + ((X2 + Y1) + (Z1 + Z2))
    ≡⟨ cong (λ w → (X1 + Y2) + w) (+-4 X2 Y1 Z1 Z2) ⟩
      (X1 + Y2) + ((X2 + Z1) + (Y1 + Z2))
    ∎

  ----------------------------------------------------------------------
  -- 2.8  THE THEOREM
  --
  -- u, v, w stand for 1/√(1+a²), 1/√(1+b²), 1/√(1+c²): they are
  -- characterised by  u² (1 + a²) = 1  etc.   Conclusion: u + v + w ≤ 3/2.

  inequality : ∀ {a b c u v w}
             → 0# < a → 0# < b → 0# < c
             → (a + b) + c ≡ (a * b) * c
             → (u * u) * (1# + a * a) ≡ 1#
             → (v * v) * (1# + b * b) ≡ 1#
             → (w * w) * (1# + c * c) ≡ 1#
             → (u + v) + w ≤ half * (1# + (1# + 1#))
  inequality {a} {b} {c} {u} {v} {w} pa pb pc con hu hv hw = final
    where
      -- Three cyclic applications of term-bound give u+u, v+v, w+w bounds.
      ta = term-bound pa pb pc con hu
      tb = term-bound pb pc pa (rot-con con) hv
      tc = term-bound pc pa pb (rot-con (rot-con con)) hw

      -- The sum of all six fractional terms equals 1+1+1 = 3.
      rhs≡3 : (((b * inv (a + b) + c * inv (a + c))
              + (c * inv (b + c) + a * inv (b + a)))
              + (a * inv (c + a) + b * inv (c + b)))
            ≡ 1# + (1# + 1#)
      rhs≡3 =
        trans (regroup (b * inv (a + b)) (c * inv (a + c))
                       (c * inv (b + c)) (a * inv (b + a))
                       (a * inv (c + a)) (b * inv (c + b)))
              (cong₂ _+_ (pair a b (+-pos pa pb))
                (cong₂ _+_ (pair a c (+-pos pa pc))
                           (pair b c (+-pos pb pc))))

      -- Combine the three cyclic bounds into a bound for doubled u,v,w.
      total : ((u + u) + (v + v)) + (w + w) ≤ 1# + (1# + 1#)
      total = ≤-respʳ rhs≡3 (+-mono (+-mono ta tb) tc)

      -- Rearrange four copies of u/v and two copies of w so each pair
      -- appears in the final expression (u+v+w)+(u+v+w).
      lhs≡ : ((u + u) + (v + v)) + (w + w) ≡ ((u + v) + w) + ((u + v) + w)
      lhs≡ = trans (cong (λ z → z + (w + w)) (+-4 u u v v))
                   (+-4 (u + v) (u + v) w w)

      -- Replace the left side with 2*(u+v+w).
      doubled : ((u + v) + w) + ((u + v) + w) ≤ 1# + (1# + 1#)
      doubled = ≤-respˡ (sym lhs≡) total

      -- Multiply the doubled-sum inequality by positive half.
      half-step : half * (((u + v) + w) + ((u + v) + w)) ≤ half * (1# + (1# + 1#))
      half-step = *-mono (<⇒≤ half-pos) doubled

      -- half*(twice the sum) = sum, so the left side becomes u+v+w.
      -- This gives the target 3/2 bound.
      final : (u + v) + w ≤ half * (1# + (1# + 1#))
      final = ≤-respˡ
                (sym (trans (distribˡ half ((u + v) + w) ((u + v) + w))
                            (dbl-h ((u + v) + w))))
                half-step