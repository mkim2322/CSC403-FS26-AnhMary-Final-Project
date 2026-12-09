{-# OPTIONS --safe --without-K #-}
-- IMO: a+b+c = abc, a,b,c > 0  ==>  Σ 1/√(1+a²) ≤ 3/2, equality iff a=b=c=√3.
-- Needs the Agda standard library (its ring solver does the algebra).
-- Only inputs: a commutative ring plus the order / inverse / sqrt rules in `Real`.
module ImoShort where

open import Level using (0ℓ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_)
open import Data.Maybe using (nothing)
open import Algebra using (CommutativeRing)
open import Algebra.Solver.Ring.AlmostCommutativeRing using (fromCommutativeRing)

record Real : Set₁ where
  field commRing : CommutativeRing 0ℓ 0ℓ
  open CommutativeRing commRing public
  infix 4 _<_
  field
    _<_      : Carrier → Carrier → Set
    <-irrefl : ∀ {x} → x < x → ⊥
    <-trans  : ∀ {x y z} → x < y → y < z → x < z
    <-resp   : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
    <-+      : ∀ {x y} z → x < y → x + z < y + z
    *-pos    : ∀ {x y} → 0# < x → 0# < y → 0# < x * y
    compare  : ∀ x y → x < y ⊎ (x ≈ y ⊎ y < x)
    0<1      : 0# < 1#
    inv sqrt : Carrier → Carrier
    inv-r    : ∀ {x} → 0# < x → x * inv x ≈ 1#
    sqrt-pos : ∀ {x} → 0# < x → 0# < sqrt x
    sqrt-sq  : ∀ {x} → 0# < x → sqrt x * sqrt x ≈ x

module Proof (R : Real) where
  open Real R
  open import Algebra.Solver.Ring.NaturalCoefficients.Default
    (fromCommutativeRing commRing (λ _ → nothing))
  open import Relation.Binary.Reasoning.Setoid setoid

  two three four half : Carrier
  two = 1# + 1# ; three = 1# + two ; four = 1# + three ; half = inv two

  -- ring identities (all by the solver)
  negsq : ∀ x → (- x) * (- x) ≈ x * x
  negsq = solve 1 (λ x → (:- x) :* (:- x) := x :* x) refl
  ninv : ∀ u → u + (- u) ≈ 0#
  ninv = solve 1 (λ u → u :+ (:- u) := con 0) refl
  dropR : ∀ w t → (w + t) + (- t) ≈ w
  dropR = solve 2 (λ w t → (w :+ t) :+ (:- t) := w) refl
  dropL : ∀ k w → (k + w) + (- k) ≈ w
  dropL = solve 2 (λ k w → (k :+ w) :+ (:- k) := w) refl
  back : ∀ w → (1# + (- w)) + w ≈ 1#
  back = solve 1 (λ w → (con 1 :+ (:- w)) :+ w := con 1) refl
  back2 : ∀ p q → (p + (- q)) + q ≈ p
  back2 = solve 2 (λ p q → (p :+ (:- q)) :+ q := p) refl
  nmul : ∀ c d → c * (- d) ≈ - (c * d)
  nmul = solve 2 (λ c d → c :* (:- d) := :- (c :* d)) refl
  nmul′ : ∀ c d → (- c) * d ≈ (- 1#) * (c * d)
  nmul′ = solve 2 (λ c d → (:- c) :* d := (:- con 1) :* (c :* d)) refl
  drop1 : ∀ u → (1# + u) + (- 1#) ≈ u
  drop1 = solve 1 (λ u → (con 1 :+ u) :+ (:- con 1) := u) refl
  three-two : (three + (- two)) ≈ 1#
  three-two = trans (+-cong (+-comm 1# two) refl) (dropL two 1#)
  swap3 : ∀ u v k → u * (v * k) ≈ v * (u * k)
  swap3 = solve 3 (λ u v k → u :* (v :* k) := v :* (u :* k)) refl
  interR : ∀ z → (1# + 1#) + (z + z) ≈ (1# + z) + (1# + z)
  interR = solve 1 (λ z → (con 1 :+ con 1) :+ (z :+ z) := (con 1 :+ z) :+ (con 1 :+ z)) refl
  rear : ∀ x y z → ((x + y) + z) + ((x + y) + z) ≈ ((x + x) + (y + y)) + (z + z)
  rear = solve 3 (λ x y z → ((x :+ y) :+ z) :+ ((x :+ y) :+ z) := ((x :+ x) :+ (y :+ y)) :+ (z :+ z)) refl
  halve : ∀ s h → (s + s) * h ≈ s * ((1# + 1#) * h)
  halve = solve 2 (λ s h → (s :+ s) :* h := s :* ((con 1 :+ con 1) :* h)) refl
  dbl : ∀ t h → (t * h) + (t * h) ≈ t * ((1# + 1#) * h)
  dbl = solve 2 (λ t h → (t :* h) :+ (t :* h) := t :* ((con 1 :+ con 1) :* h)) refl
  gapR : ∀ t u h → ((t + (- u)) * h) + (u * h) ≈ t * h
  gapR = solve 3 (λ t u h → ((t :+ (:- u)) :* h) :+ (u :* h) := t :* h) refl
  four-sq : ∀ x → (x + x) * (x + x) ≈ (x * x) * (1# + (1# + (1# + 1#)))
  four-sq = solve 1 (λ x → (x :+ x) :* (x :+ x) := (x :* x) :* (con 1 :+ (con 1 :+ (con 1 :+ con 1)))) refl
  brahma : ∀ p q x y →
    ((p * y) + (x * q)) * ((p * y) + (x * q)) + ((p * q) + (- (x * y))) * ((p * q) + (- (x * y)))
    ≈ ((x * x) + (p * p)) * ((y * y) + (q * q))
  brahma = solve 4 (λ p q x y →
    ((p :* y) :+ (x :* q)) :* ((p :* y) :+ (x :* q)) :+ ((p :* q) :+ (:- (x :* y))) :* ((p :* q) :+ (:- (x :* y)))
    := ((x :* x) :+ (p :* p)) :* ((y :* y) :+ (q :* q))) refl
  sosR : ∀ p q x y →
    ((1# + (- (x + y))) * (1# + (- (x + y))) + (p + (- q)) * (p + (- q)))
    + (((x + y) + ((p * q) + (- (x * y)))) + ((x + y) + ((p * q) + (- (x * y)))))
    ≈ 1# + (((x * x) + (p * p)) + ((y * y) + (q * q)))
  sosR = solve 4 (λ p q x y →
    ((con 1 :+ (:- (x :+ y))) :* (con 1 :+ (:- (x :+ y))) :+ (p :+ (:- q)) :* (p :+ (:- q)))
    :+ (((x :+ y) :+ ((p :* q) :+ (:- (x :* y)))) :+ ((x :+ y) :+ ((p :* q) :+ (:- (x :* y)))))
    := con 1 :+ (((x :* x) :+ (p :* p)) :+ ((y :* y) :+ (q :* q)))) refl

  -- order facts
  nz : ∀ {x} → 0# < x → x ≈ 0# → ⊥
  nz h e = <-irrefl (<-resp refl (sym e) h)

  Nn : Carrier → Set
  Nn x = (0# < x) ⊎ (0# ≈ x)

  neg-pos : ∀ {x} → x < 0# → 0# < (- x)
  neg-pos {x} h = <-resp (ninv x) (+-identityˡ (- x)) (<-+ (- x) h)

  sq≥0 : ∀ x → Nn (x * x)
  sq≥0 x with compare 0# x
  ... | inj₁ h = inj₁ (*-pos h h)
  ... | inj₂ (inj₁ e) = inj₂ (sym (trans (*-cong (sym e) refl) (zeroˡ x)))
  ... | inj₂ (inj₂ h) = inj₁ (<-resp refl (negsq x) (*-pos (neg-pos h) (neg-pos h)))

  pos+ : ∀ {x y} → 0# < x → Nn y → 0# < (x + y)
  pos+ {x} {y} hx (inj₁ hy) = <-trans hy (<-resp (+-identityˡ y) refl (<-+ y hx))
  pos+ {x} {y} hx (inj₂ e) =
    <-resp refl (sym (trans (+-cong refl (sym e)) (+-identityʳ x))) hx

  nn+ : ∀ {x y} → Nn x → Nn y → Nn (x + y)
  nn+ (inj₁ hx) hy = inj₁ (pos+ hx hy)
  nn+ {x} {y} (inj₂ e) (inj₁ hy) =
    inj₁ (<-resp refl (sym (trans (+-cong (sym e) refl) (+-identityˡ y))) hy)
  nn+ (inj₂ e) (inj₂ f) = inj₂ (sym (trans (+-cong (sym e) (sym f)) (+-identityˡ 0#)))

  nn-zero : ∀ {x y} → Nn x → Nn y → x + y ≈ 0# → x ≈ 0#
  nn-zero (inj₁ hx) hy e = ⊥-elim (nz (pos+ hx hy) e)
  nn-zero (inj₂ e0) hy e = sym e0

  sq-zero : ∀ x → x * x ≈ 0# → x ≈ 0#
  sq-zero x e with compare 0# x
  ... | inj₁ h = ⊥-elim (nz (*-pos h h) e)
  ... | inj₂ (inj₁ e0) = sym e0
  ... | inj₂ (inj₂ h) = ⊥-elim (nz (*-pos (neg-pos h) (neg-pos h)) (trans (negsq x) e))

  inv-pos : ∀ {x} → 0# < x → 0# < inv x
  inv-pos {x} hx with compare 0# (inv x)
  ... | inj₁ h = h
  ... | inj₂ (inj₁ e) =
    ⊥-elim (nz 0<1 (trans (sym (inv-r hx)) (trans (*-cong refl (sym e)) (zeroʳ x))))
  ... | inj₂ (inj₂ h) =
    ⊥-elim (nz (pos+ h1 (inj₁ 0<1)) (trans (+-comm (- 1#) 1#) (ninv 1#)))
    where h1 : 0# < (- 1#)
          h1 = <-resp refl (trans (nmul x (inv x)) (-‿cong (inv-r hx))) (*-pos hx (neg-pos h))

  same-factor : ∀ u v k → u * k ≈ 1# → v * k ≈ 1# → u ≈ v
  same-factor u v k hu hv = begin
    u ≈⟨ sym (*-identityʳ u) ⟩ u * 1# ≈⟨ *-cong refl (sym hv) ⟩ u * (v * k)
      ≈⟨ swap3 u v k ⟩ v * (u * k) ≈⟨ *-cong refl hu ⟩ v * 1# ≈⟨ *-identityʳ v ⟩ v ∎

  equal-squares : ∀ u v → 0# < u → 0# < v → u * u ≈ v * v → u ≈ v
  equal-squares u v hu hv e = go (compare 0# (u + (- v)))
    where
      s>0 = pos+ hu (inj₁ hv)
      ds0 : ((u + (- v)) * (u + v)) ≈ 0#
      ds0 = trans (solve 2 (λ u v → (u :+ (:- v)) :* (u :+ v) := u :* u :+ (:- (v :* v))) refl u v)
                  (trans (+-cong e refl) (ninv (v * v)))
      go : 0# < (u + (- v)) ⊎ (0# ≈ (u + (- v)) ⊎ (u + (- v)) < 0#) → u ≈ v
      go (inj₁ h) = ⊥-elim (nz (*-pos h s>0) ds0)
      go (inj₂ (inj₁ e0)) = trans (sym (back2 u v)) (trans (+-cong (sym e0) refl) (+-identityˡ v))
      go (inj₂ (inj₂ h)) =
        ⊥-elim (nz (*-pos (neg-pos h) s>0) (trans (nmul′ _ _) (trans (*-cong refl ds0) (zeroʳ (- 1#)))))

  -- cos(arctan t) = 1/√(1+t²), sin(arctan t) = t·cos(arctan t)
  cosOf : Carrier → Carrier
  cosOf t = inv (sqrt (1# + t * t))

  pos1 : ∀ t → 0# < (1# + t * t)
  pos1 t = pos+ 0<1 (sq≥0 t)

  cos>0 : ∀ t → 0# < cosOf t
  cos>0 t = inv-pos (sqrt-pos (pos1 t))

  normed : ∀ t → (cosOf t * cosOf t) * (1# + t * t) ≈ 1#
  normed t = begin
    (w * w) * (1# + t * t) ≈⟨ *-cong refl (sym (sqrt-sq (pos1 t))) ⟩
    (w * w) * (r * r) ≈⟨ solve 2 (λ w r → (w :* w) :* (r :* r) := (r :* w) :* (r :* w)) refl w r ⟩
    (r * w) * (r * w) ≈⟨ *-cong rw rw ⟩ 1# * 1# ≈⟨ *-identityˡ 1# ⟩ 1# ∎
    where r = sqrt (1# + t * t)
          w = cosOf t
          rw : r * w ≈ 1#
          rw = inv-r (sqrt-pos (pos1 t))

  pyth : ∀ t → (cosOf t * cosOf t) + ((t * cosOf t) * (t * cosOf t)) ≈ 1#
  pyth t = trans (solve 2 (λ w t → w :* w :+ (t :* w) :* (t :* w) := (w :* w) :* (con 1 :+ t :* t)) refl (cosOf t) t)
                 (normed t)

  half→√3 : ∀ t → 0# < t → cosOf t + cosOf t ≈ 1# → t ≈ sqrt three
  half→√3 t ht h = equal-squares t (sqrt three) ht (sqrt-pos 0<three) (trans tt3 (sym (sqrt-sq 0<three)))
    where
      0<three = pos+ 0<1 (inj₁ (pos+ 0<1 (inj₁ 0<1)))
      x = cosOf t
      x4 : (x * x) * four ≈ 1#
      x4 = trans (sym (four-sq x)) (trans (*-cong h h) (*-identityˡ 1#))
      same : (1# + t * t) ≈ four
      same = same-factor _ _ (x * x) (trans (*-comm _ _) (normed t)) (trans (*-comm _ _) x4)
      tt3 : t * t ≈ three
      tt3 = trans (sym (drop1 (t * t))) (trans (+-cong same refl) (drop1 three))

  √3→half : ∀ t → t ≈ sqrt three → cosOf t + cosOf t ≈ 1#
  √3→half t h = equal-squares (x + x) 1# (pos+ (cos>0 t) (inj₁ (cos>0 t))) 0<1
      (trans (four-sq x) (trans (*-cong refl (sym 1+tt)) (trans (normed t) (sym (*-identityˡ 1#)))))
    where
      0<three = pos+ 0<1 (inj₁ (pos+ 0<1 (inj₁ 0<1)))
      x = cosOf t
      1+tt : (1# + t * t) ≈ four
      1+tt = +-cong refl (trans (*-cong h h) (sqrt-sq 0<three))

  module Solve (a b c : Carrier) (ha : 0# < a) (hb : 0# < b) (hc : 0# < c)
               (hyp : (a + b) + c ≈ (a * b) * c) where
    x = cosOf a ; y = cosOf b ; z = cosOf c
    p = a * x ; q = b * y                     -- sin A, sin B
    d = (a * b) + (- 1#)
    m = (p * q) + (- (x * y))                  -- -cos (A+B)
    s = (p * y) + (x * q)                      -- sin (A+B)
    S = (x + y) + z
    T = S + S
    u = 1# + (- (x + y))
    v = p + (- q)
    W = (u * u) + (v * v)

    0<two = pos+ 0<1 (inj₁ 0<1)
    two·half : two * half ≈ 1#
    two·half = inv-r 0<two

    -- tan(A+B) = -c in division-free form:  a+b = c(ab-1)
    a+b≈cd : a + b ≈ c * d
    a+b≈cd = trans (sym (solve 3 (λ a b c → ((a :+ b) :+ c) :+ (:- c) := a :+ b) refl a b c))
             (trans (+-cong hyp refl)
               (solve 3 (λ a b c → (a :* b) :* c :+ (:- c) := c :* ((a :* b) :+ (:- con 1))) refl a b c))

    a+b>0 = pos+ ha (inj₁ hb)

    d>0 : 0# < d
    d>0 with compare 0# d
    ... | inj₁ h = h
    ... | inj₂ (inj₁ e) = ⊥-elim (nz a+b>0 (trans a+b≈cd (trans (*-cong refl (sym e)) (zeroʳ c))))
    ... | inj₂ (inj₂ h) = ⊥-elim (nz (pos+ a+b>0 (inj₁ n)) (ninv (a + b)))
      where n : 0# < (- (a + b))
            n = <-resp refl (trans (nmul c d) (-‿cong (sym a+b≈cd))) (*-pos hc (neg-pos h))

    m≈ : m ≈ (x * y) * d
    m≈ = solve 4 (λ a b x y → ((a :* x) :* (b :* y)) :+ (:- (x :* y)) := (x :* y) :* ((a :* b) :+ (:- con 1))) refl a b x y

    m>0 : 0# < m
    m>0 = <-resp refl (sym m≈) (*-pos (*-pos (cos>0 a) (cos>0 b)) d>0)

    s≈cm : s ≈ c * m
    s≈cm = trans (solve 4 (λ a b x y → ((a :* x) :* y) :+ (x :* (b :* y)) := (x :* y) :* (a :+ b)) refl a b x y)
           (trans (*-cong refl a+b≈cd)
             (trans (solve 3 (λ k c d → k :* (c :* d) := c :* (k :* d)) refl (x * y) c d)
                    (*-cong refl (sym m≈))))

    circle : (s * s) + (m * m) ≈ 1#
    circle = trans (brahma p q x y) (trans (*-cong (pyth a) (pyth b)) (*-identityˡ 1#))

    mm : (m * m) * (1# + c * c) ≈ 1#
    mm = trans (sym (solve 2 (λ c m → (c :* m) :* (c :* m) :+ m :* m := (m :* m) :* (con 1 :+ c :* c)) refl c m))
         (trans (+-cong (*-cong (sym s≈cm) (sym s≈cm)) refl) circle)

    -- cos C = -cos(A+B)
    z≈m : z ≈ m
    z≈m = equal-squares z m (cos>0 c) m>0
            (sym (same-factor _ _ _ mm (normed c)))

    sos : W + T ≈ three
    sos = trans (+-cong refl (+-cong e e)) (trans (sosR p q x y) (+-cong refl (+-cong (pyth a) (pyth b))))
      where e = +-cong (refl {x + y}) z≈m

    W≥0 : Nn W
    W≥0 = nn+ (sq≥0 u) (sq≥0 v)

    S≈Th : S ≈ T * half
    S≈Th = sym (trans (halve S half) (trans (*-cong refl two·half) (*-identityʳ S)))

    -- THE INEQUALITY:  cos A + cos B + cos C ≤ 3/2
    inequality : (S < three * half) ⊎ (S ≈ three * half)
    inequality with W≥0
    ... | inj₂ e = inj₂ (trans S≈Th (*-cong (trans (sym (+-identityˡ T)) (trans (+-cong e refl) sos)) refl))
    ... | inj₁ h = inj₁ (<-resp (sym S≈Th) refl (<-resp (+-identityˡ _) (gapR three T half) (<-+ (T * half) pos)))
      where gap : 0# < (three + (- T))
            gap = <-resp (ninv T) refl (<-+ (- T) (<-resp (+-identityˡ T) sos (<-+ T h)))
            pos : 0# < ((three + (- T)) * half)
            pos = *-pos gap (inv-pos 0<two)

    -- EQUALITY ⇒ a = b = c = √3
    only-if : S ≈ three * half → (a ≈ sqrt three) × ((b ≈ sqrt three) × (c ≈ sqrt three))
    only-if e = half→√3 a ha x+x , (half→√3 b hb y+y , half→√3 c hc z+z)
      where
        T≈3 : T ≈ three
        T≈3 = trans (+-cong e e) (trans (dbl three half) (trans (*-cong refl two·half) (*-identityʳ three)))
        W≈0 : W ≈ 0#
        W≈0 = trans (sym (dropR W T)) (trans (+-cong sos (-‿cong T≈3)) (ninv three))
        u≈0 : u ≈ 0#
        u≈0 = sq-zero u (nn-zero (sq≥0 u) (sq≥0 v) W≈0)
        v≈0 : v ≈ 0#
        v≈0 = sq-zero v (nn-zero (sq≥0 v) (sq≥0 u) (trans (+-comm (v * v) (u * u)) W≈0))
        x+y : x + y ≈ 1#
        x+y = trans (sym (+-identityˡ (x + y))) (trans (+-cong (sym u≈0) refl) (back (x + y)))
        p≈q : p ≈ q
        p≈q = trans (sym (back2 p q)) (trans (+-cong v≈0 refl) (+-identityˡ q))
        xx≈yy : x * x ≈ y * y
        xx≈yy = trans (sym (dropR (x * x) (p * p)))
                (trans (+-cong (trans (pyth a) (sym (pyth b))) refl)
                (trans (+-cong refl (-‿cong (*-cong p≈q p≈q))) (dropR (y * y) (q * q))))
        x≈y : x ≈ y
        x≈y = equal-squares x y (cos>0 a) (cos>0 b) xx≈yy
        x+x : x + x ≈ 1#
        x+x = trans (+-cong refl x≈y) x+y
        y+y : y + y ≈ 1#
        y+y = trans (+-cong (sym x≈y) refl) x+y
        z+z : z + z ≈ 1#
        z+z = trans (sym (dropL two (z + z)))
              (trans (+-cong (trans (interR z) (trans (sym (+-cong (+-cong x+y refl) (+-cong x+y refl))) T≈3)) refl)
                     three-two)

    -- EQUALITY ⇐ a = b = c = √3
    if : a ≈ sqrt three → b ≈ sqrt three → c ≈ sqrt three → S ≈ three * half
    if ea eb ec = trans S≈Th (*-cong (trans (rear x y z)
                    (trans (+-cong (+-cong (√3→half a ea) (√3→half b eb)) (√3→half c ec))
                           (+-comm two 1#))) refl)
