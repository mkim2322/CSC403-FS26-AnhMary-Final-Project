module TanSum where

open import Agda.Builtin.Equality

data ⊥ : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x x′ : A} {y y′ : B}
      → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
cong₂ f refl refl = refl

infixr 2 _∙_
_∙_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ = trans

module Tangent
  (F : Set)
  (0# 1# : F)
  (_+_ _-_ _*_ : F → F → F)
  (_⁻¹ : F → F)
  (*-assoc    : ∀ x y z → (_*_ (_*_ x y) z) ≡ (_*_ x (_*_ y z)))
  (*-comm     : ∀ x y → _*_ x y ≡ _*_ y x)
  (*-identityʳ : ∀ x → _*_ x 1# ≡ x)
  (zeroʳ      : ∀ x → _*_ x 0# ≡ 0#)
  (distrib-+  : ∀ x y z → _*_ x (_+_ y z) ≡ _+_ (_*_ x y) (_*_ x z))
  (distrib-−  : ∀ x y z → _*_ x (_-_ y z) ≡ _-_ (_*_ x y) (_*_ x z))
  (inverseʳ   : ∀ x → (x ≡ 0# → ⊥) → _*_ x (x ⁻¹) ≡ 1#)
  (Angle : Set)
  (_⊹_ : Angle → Angle → Angle)
  (sin cos : Angle → F)
  (sin-add : ∀ α β → sin (α ⊹ β)
             ≡ _+_ (_*_ (sin α) (cos β)) (_*_ (cos α) (sin β)))
  (cos-add : ∀ α β → cos (α ⊹ β)
             ≡ _-_ (_*_ (cos α) (cos β)) (_*_ (sin α) (sin β)))
  where

  tan : Angle → F
  tan θ = _*_ (sin θ) (cos θ ⁻¹)

  -- (a b)(c d) = (a c)(b d)
  interchange : ∀ a b c d →
    _*_ (_*_ a b) (_*_ c d) ≡ _*_ (_*_ a c) (_*_ b d)
  interchange a b c d =
      *-assoc a b (_*_ c d)
    ∙ cong (_*_ a) ( sym (*-assoc b c d)
                   ∙ cong (λ z → _*_ z d) (*-comm b c)
                   ∙ *-assoc c b d)
    ∙ sym (*-assoc a c (_*_ b d))

  -- cos θ · tan θ = sin θ
  cos*tan : ∀ θ → (cos θ ≡ 0# → ⊥) → _*_ (cos θ) (tan θ) ≡ sin θ
  cos*tan θ nz =
      sym (*-assoc (cos θ) (sin θ) (cos θ ⁻¹))
    ∙ cong (λ z → _*_ z (cos θ ⁻¹)) (*-comm (cos θ) (sin θ))
    ∙ *-assoc (sin θ) (cos θ) (cos θ ⁻¹)
    ∙ cong (_*_ (sin θ)) (inverseʳ (cos θ) nz)
    ∙ *-identityʳ (sin θ)

  module Sum
    (α β : Angle)
    (cα≠0  : cos α ≡ 0# → ⊥)
    (cβ≠0  : cos β ≡ 0# → ⊥)
    (cαβ≠0 : cos (α ⊹ β) ≡ 0# → ⊥)
    where

    k N D S C : F
    k = _*_ (cos α) (cos β)
    N = _+_ (tan α) (tan β)
    D = _-_ 1# (_*_ (tan α) (tan β))
    S = sin (α ⊹ β)
    C = cos (α ⊹ β)

    kN≡S : _*_ k N ≡ S
    kN≡S =
        distrib-+ k (tan α) (tan β)
      ∙ cong₂ _+_
          ( cong (λ z → _*_ z (tan α)) (*-comm (cos α) (cos β))
          ∙ *-assoc (cos β) (cos α) (tan α)
          ∙ cong (_*_ (cos β)) (cos*tan α cα≠0)
          ∙ *-comm (cos β) (sin α))
          ( *-assoc (cos α) (cos β) (tan β)
          ∙ cong (_*_ (cos α)) (cos*tan β cβ≠0))
      ∙ sym (sin-add α β)

    kD≡C : _*_ k D ≡ C
    kD≡C =
        distrib-− k 1# (_*_ (tan α) (tan β))
      ∙ cong₂ _-_
          (*-identityʳ k)
          ( interchange (cos α) (cos β) (tan α) (tan β)
          ∙ cong₂ _*_ (cos*tan α cα≠0) (cos*tan β cβ≠0))
      ∙ sym (cos-add α β)

    -- the denominator is automatically nonzero
    D≠0 : D ≡ 0# → ⊥
    D≠0 D≡0 = cαβ≠0 (sym kD≡C ∙ cong (_*_ k) D≡0 ∙ zeroʳ k)

    -- division-free form
    tan-add-mul : _*_ (tan (α ⊹ β)) D ≡ N
    tan-add-mul =
        *-assoc S (C ⁻¹) D
      ∙ cong (λ z → _*_ z (_*_ (C ⁻¹) D)) (sym kN≡S ∙ *-comm k N)
      ∙ interchange N k (C ⁻¹) D
      ∙ cong (_*_ (_*_ N (C ⁻¹))) kD≡C
      ∙ *-assoc N (C ⁻¹) C
      ∙ cong (_*_ N) (*-comm (C ⁻¹) C ∙ inverseʳ C cαβ≠0)
      ∙ *-identityʳ N

    -- tan(α+β) = (tan α + tan β) · (1 − tan α tan β)⁻¹
    tan-add : tan (α ⊹ β) ≡ _*_ N (D ⁻¹)
    tan-add =
        sym (*-identityʳ (tan (α ⊹ β)))
      ∙ cong (_*_ (tan (α ⊹ β))) (sym (inverseʳ D D≠0))
      ∙ sym (*-assoc (tan (α ⊹ β)) D (D ⁻¹))
      ∙ cong (λ z → _*_ z (D ⁻¹)) tan-add-mul

      -- updated