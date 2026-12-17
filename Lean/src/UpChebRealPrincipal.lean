import UpChebRealClass
import UpChebRealSplit
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

namespace Erdos137.PrimeSplit
open NumberField Filter Finset OAI.NumberTheory.Transcendence Arith Arith.Local Real
open PeriodRelations.Frobenius
open scoped Classical Topology
noncomputable section

theorem principal_base (K : IntermediateField ℚ ℂ) [NumberField K]
    (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ u : ℝ in atTop, ∃ v : FinPlace K, v.e = 1 ∧ v.f = 1 ∧ v.asIdeal.IsPrincipal ∧
      N < v.resPrime.val ∧ u < log v.resPrime.val ∧ log v.resPrime.val ≤ u + ξ := by
  obtain ⟨L,hL,hG,h,good⟩ := principal_cover K
  filter_upwards [fixed_log_window L N hξ] with u hu
  obtain ⟨w,_,he,hf,hN,hl,hr⟩ := hu
  obtain ⟨g,p,ι,rfl,hg⟩ := frobs_nonempty w
  have hf' : (finPlace K ι).f = 1 :=
    (mul_eq_one.mp ((FinPlace.f_eq (comap_finPlace ι h)).symm.trans hf)).1
  have he' : (finPlace K ι).e = 1 :=
    (mul_eq_one.mp ((FinPlace.e_eq (comap_finPlace ι h)).symm.trans he)).1
  have hpr : (finPlace K ι).resPrime = (finPlace L ι).resPrime :=
    Subtype.ext ((resPrime_finPlace K ι).trans (resPrime_finPlace L ι).symm)
  have heq : resCard K ι = resCard L ι := by
    rw [resCard_eq_pow,resCard_eq_pow,resDeg_eq_f,resDeg_eq_f,hf,hf']
  refine ⟨finPlace K ι,he',hf',good p.val ι g ?_,by rwa [hpr],by rwa [hpr],by rwa [hpr]⟩
  obtain ⟨τ,⟨hτ,hg⟩,ht⟩ := hg
  exact ⟨τ,⟨localGal_antitone ι h hτ,by rwa [heq]⟩,ht⟩

theorem principal_pullback {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K ≃+* L) {w : FinPlace L} (hw : w.asIdeal.IsPrincipal) :
    ∃ a : 𝓞 K, Ideal.span {a} = (w.comap f.toRingHom).asIdeal := by
  let e := RingOfIntegers.mapRingEquiv f
  let a := Submodule.IsPrincipal.generator w.asIdeal
  refine ⟨e.symm a,?_⟩
  ext x
  rw [FinPlace.mem_comap_asIdeal,Ideal.mem_span_singleton]
  change _ ↔ e x ∈ w.asIdeal
  rw [← Ideal.span_singleton_generator w.asIdeal,Ideal.mem_span_singleton]
  change _ ↔ a ∣ e x
  constructor
  · intro h
    simpa using map_dvd e h
  · intro h
    simpa using map_dvd e.symm h

theorem principal_window (K : Type) [Field K] [NumberField K]
    (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ u : ℝ in atTop, ∃ (v : FinPlace K) (a : 𝓞 K), Ideal.span {a} = v.asIdeal ∧
      v.abv (discr K) = 1 ∧ v.e = 1 ∧ v.f = 1 ∧ N < v.resPrime.val ∧
      u < log v.resPrime.val ∧ log v.resPrime.val ≤ u + ξ := by
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let L := ι.fieldRange
  let f : K ≃ₐ[ℚ] L := ι.equivFieldRange
  let : FiniteDimensional ℚ L := FiniteDimensional.of_injective f.symm.toLinearMap f.symm.injective
  let : NumberField L := ⟨⟩
  have h : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp h).image (fun v => v.resPrime.val)).bddAbove
  filter_upwards [principal_base L (max N M) hξ] with u hu
  obtain ⟨w,he,hf,hp,hN,hl,hr⟩ := hu
  let v := w.comap f.toRingEquiv.toRingHom
  have hv : v.resPrime = w.resPrime := FinPlace.resPrime_comap _ _
  have hne : max N M < v.resPrime.val := by rwa [hv]
  have hd : v.abv (discr K) = 1 :=
    of_not_not fun he => (lt_of_le_of_lt (le_max_right _ _) hne).not_ge (hM ⟨v,he,rfl⟩)
  have hf' : v.f = 1 :=
    (mul_eq_one.mp ((FinPlace.f_eq (i:=f.toRingEquiv.toRingHom) (w:=w) rfl).symm.trans hf)).1
  obtain ⟨a,ha⟩ := principal_pullback f.toRingEquiv hp
  exact ⟨v,a,ha,hd,e_one hd,hf',(le_max_left _ _).trans_lt hne,by rwa [hv],by rwa [hv]⟩

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.principal_window
