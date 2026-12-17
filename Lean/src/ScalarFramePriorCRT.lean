import ScalarFramePriorResidue
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

variable {I : Type} [Fintype I]

structure Step (v : FinPlace K) (I : Type) [Fintype I] where
  g : I → Gal(K/ℚ)
  distinct : Function.Injective fun i => ((g i)⁻¹ • v).asIdeal
  factor : 𝓞 K
  principal : Ideal.span {factor} = ∏ i, ((g i)⁻¹ • v).asIdeal

namespace Step
variable (s : Step v I)
def ideal := Ideal.span {s.factor}
abbrev Digit := 𝓞 K ⧸ s.ideal

theorem digit_card (hf : v.f = 1) :
    Nat.card s.Digit = v.resPrime.val ^ Fintype.card I := by
  calc Nat.card s.Digit = Ideal.absNorm s.ideal := (Ideal.absNorm_apply _).symm
       _ = _ := by simp [ideal,s.principal,map_prod,v.absNorm_eq,hf]

theorem intersect : s.ideal = ⨅ i, ((s.g i)⁻¹ • v).asIdeal := by
  rw [ideal,s.principal,Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp
  intro i _ j _ hij
  exact Ideal.isCoprime_of_isMaximal (s.distinct.ne hij)

open scoped Pointwise in
theorem test (y : 𝓞 K) :
    y ∈ s.ideal ↔ ∀ i, s.g i • y ∈ v.asIdeal := by
  rw [s.intersect,Submodule.mem_iInf]
  simp only [FinPlace.asIdeal_smul,Ideal.mem_pointwise_smul_iff_inv_smul_mem,inv_inv]

theorem factor_dvd : s.factor ∣ (v.resPrime.val : 𝓞 K) := by
  rw [← Ideal.mem_span_singleton]
  apply (s.test _).mpr
  intro i
  have h : s.g i • (v.resPrime.val : 𝓞 K) = (v.resPrime.val : 𝓞 K) :=
    map_natCast (MulSemiringAction.toRingHom _ _ _) _
  rw [h]
  exact v.resPrime_mem

def lift (d : s.Digit) : 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K) (modO v.resPrime.val (Ideal.Quotient.mk_surjective d).choose)

theorem lifted (d : s.Digit) : Ideal.Quotient.mk s.ideal (s.lift d) = d := by
  refine Eq.trans ?_ (Ideal.Quotient.mk_surjective d).choose_spec
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply dvd_trans s.factor_dvd
  rw [← modO_eq_zero,map_sub,lift,ModO.modO_rep,sub_self]

def put (x : 𝓞 K) (d : s.Digit) := s.factor*x+s.lift d

theorem put_mod (x : 𝓞 K) (d : s.Digit) : Ideal.Quotient.mk s.ideal (s.put x d) = d := by
  have hz : Ideal.Quotient.mk s.ideal s.factor = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [put,map_add,map_mul,hz,zero_mul,zero_add,s.lifted]

theorem separate (x y : 𝓞 K) (d e : s.Digit)
    (h : ∀ i, Ideal.Quotient.mk v.asIdeal (s.g i • s.put x d) =
      Ideal.Quotient.mk v.asIdeal (s.g i • s.put y e)) : d = e := by
  have h' : s.put x d - s.put y e ∈ s.ideal := by
    rw [s.test]
    intro i
    rw [smul_sub]
    exact Ideal.Quotient.eq.mp (h i)
  simpa only [s.put_mod] using Ideal.Quotient.eq.mpr h'
end Step

end
end Erdos137.Scalar.Frame.Cold.Prior
