import ScalarClusters
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos137.Scalar.Sink
open NumberField Erdos137.Relative
open scoped Classical
noncomputable section

namespace Family
variable {G K M : Type} [Field K] [Fintype G] {X : ℕ}

/-- Partition by the unsigned cyclotomic exponent. No uniform fibre
cardinality is needed for the common quotient and its order lists. -/
def ofPartition (group : G × Bool → M) (side : G × Bool → Bool)
    {U : M → Type} (D : ∀ m, (Bool × Cell X → ℕ) → U m → ℕ)
    (hm : ∀ m, Monotone (D m)) (hz : ∀ m, D m 0 = 0)
    (A : G × Bool → Matrix (Fin 2) (Fin 2) K) (hd : ∀ j, (A j).det ≠ 0) :
    Family G K M X where
  J m := {j // group j = m}
  finite _ := inferInstance
  U := U
  slice m := {
    label j := j.val
    side j := side j.val
    D := D m
    mono := hm m
    zero := hz m }
  labels := Equiv.sigmaFiberEquiv group
  agree _ _ := rfl
  A _ j := A j.val
  det _ j := hd j.val
end Family

namespace Cyclotomic
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M)

def expo (g : Gal(E/ℚ)) := (hζ.autToPow ℚ g : ZMod M).val

theorem bounds (hm : 1 < M) (g : Gal(E/ℚ)) : 0 < expo hζ g ∧ expo hζ g < M := by
  refine ⟨?_,ZMod.val_lt _⟩
  by_contra! hn
  have h0 : (hζ.autToPow ℚ g : ZMod M).val = 0 := Nat.eq_zero_of_le_zero hn
  have h := ZMod.val_coe_unit_coprime (hζ.autToPow ℚ g)
  rw [h0,Nat.coprime_zero_left] at h
  omega

theorem flip (hm : 1 < M) {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    (g : Gal(E/ℚ)) : expo hζ (c*g) = M - expo hζ g := by
  obtain ⟨hl,hu⟩ := bounds hζ hm g
  apply hζ.pow_inj (bounds hζ hm _).2 (by omega)
  have he (j : Gal(E/ℚ)) : ζ ^ expo hζ j = j ζ := hζ.autToPow_spec ℚ j
  apply mul_right_cancel₀ (show ζ ^ expo hζ g ≠ 0 from
    pow_ne_zero _ (hζ.isUnit (NeZero.ne M)).ne_zero)
  rw [← pow_add,← pow_add,Nat.sub_add_cancel hu.le,hζ.pow_eq_one,pow_add,he,he]
  apply φ.injective
  have hp : IsPrimitiveRoot (φ (g ζ)) M := (hζ.map_of_injective g.injective).map_of_injective φ.injective
  rw [map_mul,AlgEquiv.mul_apply,hc.eq,map_one]
  exact (Complex.conj_mul' (φ (g ζ))).trans (by simp [hp.norm'_eq_one (NeZero.ne M)])

def group (g : Gal(E/ℚ)) : Fin M :=
  ⟨min (expo hζ g) (M-expo hζ g),lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)⟩

def side (g : Gal(E/ℚ)) := decide (expo hζ g < M-expo hζ g)

theorem exchange (hm : 1 < M) (ho : M%2 = 1)
    {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    (g : Gal(E/ℚ)) : group hζ (c*g) = group hζ g ∧ side hζ (c*g) ≠ side hζ g := by
  have hu := (bounds hζ hm g).2
  constructor
  · apply Fin.ext
    simp only [group,flip hζ hm hc,Nat.sub_sub_self hu.le,min_comm]
  · simp only [side,flip hζ hm hc,Nat.sub_sub_self hu.le,ne_eq,decide_eq_decide]
    omega
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
    [IsGalois ℚ E] [IsGalois F E] [IsTotallyReal F]

theorem linked (hF : Module.finrank ℚ F = 2) (hm : 1 < M) (ho : M%2 = 1)
    {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    (s z : Gal(E/F) × Bool) (hg : baseEquiv hF z = c * baseEquiv hF s) :
    group hζ (baseEquiv hF z) = group hζ (baseEquiv hF s) ∧
    side hζ (baseEquiv hF z) ≠ side hζ (baseEquiv hF s) ∧
    z.2 = s.2 := by
  have he := exchange hζ hm ho hc (baseEquiv hF s)
  rw [← hg] at he
  rw [baseEquiv_conj hF hc] at hg
  have h := congrArg Prod.snd ((baseEquiv hF).injective hg)
  exact ⟨he.1,he.2,h⟩
end Cyclotomic
end
end Erdos137.Scalar.Sink
