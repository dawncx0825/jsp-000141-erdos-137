import OAI.NumberTheory.Transcendence.Proofs.ClassFieldTheory
import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.Adele.Ray

/- The finite annihilator argument uses the class map and duality from
   OpenAI math d8a83e95, Arith.Adele.Ideal and Arith.CFT.Dual. -/
namespace Erdos137.PrimeSplit
open NumberField Filter Finset OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open scoped Classical Topology
noncomputable section

theorem principal_cover (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, ∃ _ : NumberField L, IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : GK L),
        IsGeoFrobK K ι (Subgroup.inclusion (GK_antitone h) g) →
          (finPlace K ι).asIdeal.IsPrincipal := by
  let : CFT.Full := CFT.Full.assembled
  let U := (Idele.classMap (K:=K)).ker
  have hd : Idele.diag.range ≤ U := by
    rw [show U = _ from Idele.ker_classMap]
    exact le_sup_right
  have hu : IsOpen (U : Set (Idele K)) := by
    rw [show U = _ from Idele.ker_classMap]
    exact Subgroup.isOpen_mono le_sup_left (Idele.isOpen_level ∅)
  have := Idele.finiteIndex hu hd
  let A := Hecke.ann U
  have hcard : Nat.card A = U.index := Hecke.card_ann hu hd
  have : Finite A := Nat.finite_of_card_ne_zero
    (hcard.trans_ne Subgroup.FiniteIndex.index_ne_zero)
  have near : ∀ᶠ x : GK K in 𝓝 1, ∀ ψ : A, ψ.val.galois x = 1 :=
    eventually_all.mpr fun ψ => ψ.val.galois.isOpen_ker.mem_nhds ψ.val.galois.ker.one_mem
  obtain ⟨L,hL,hG,h,good⟩ := exists_galois_GK_subset' K near
  refine ⟨L,hL,hG,h,?_⟩
  intro p hp ι g hg
  let v := finPlace K ι
  let d := Idele.single (Place.fin v) v.uniformizer
  have hm : d ∈ U := by
    by_contra hn
    obtain ⟨ψ,hψ,hh⟩ := Hecke.separates hu hd hn
    have hnr : ψ.Unramified v := by
      apply Hecke.unramified_iff.mpr
      intro x hx
      apply hψ
      rw [MonoidHom.mem_ker,Idele.classMap_single,hx,zpow_zero]
    have he := (Hecke.match_galois ψ).euler ι hnr
      (g := (Subgroup.inclusion (GK_antitone h) g)⁻¹) (by rwa [inv_inv])
    rw [hnr.euler_eq] at he
    exact hh (he.trans (good g⁻¹ ⟨ψ,hψ⟩))
  change Idele.classMap (Idele.single (Place.fin v) v.uniformizer) = 1 at hm
  rw [Idele.classMap_single,FinPlace.ord_uniformizer,zpow_one,ClassGroup.mk0_eq_one_iff] at hm
  exact hm

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.principal_cover
