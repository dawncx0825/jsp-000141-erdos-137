import UpChebBands
import UpPoleShare
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open scoped Topology Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (a : Gal(E/ℚ)) (I : Band) (ρ s : ℝ)

def classAt (p : Nat.Primes) := (pPlaces E p.val).filter (fun v => frob v = a)

def selected := (cut I ρ s).biUnion (classAt a)

theorem class_iff (v : FinPlace E) (p : Nat.Primes) :
    v ∈ classAt a p ↔ v.resPrime = p ∧ frob v = a := by
  rw [classAt,mem_filter,mem_pPlaces]
  exact and_congr (Subtype.ext_iff.symm) Iff.rfl

theorem selected_iff (v : FinPlace E) :
    v ∈ selected a I ρ s ↔ v.resPrime ∈ cut I ρ s ∧ frob v = a := by
  simp [selected,class_iff]

theorem selected_mass :
    weighted (selected a I ρ s) (fun v => log v.resPrime.val) =
      ∑ p ∈ cut I ρ s, share a p * log p.val := by
  unfold weighted selected
  rw [sum_biUnion]
  · refine sum_congr rfl fun p _ => ?_
    have he : share a p = ∑ v ∈ classAt a p, v.place.weight := by
      simp only [share,classAt,sum_filter,mul_ite,mul_one,mul_zero]
    rw [he,sum_mul]
    exact sum_congr rfl fun v hv => congrArg (fun r : Nat.Primes => v.place.weight * log r.val) (((class_iff a v p).mp hv).1)
  · intro p _ q _ h
    exact disjoint_left.mpr fun v hv hw => h
      (((class_iff a v p).mp hv).1.symm.trans ((class_iff a v q).mp hw).1)

theorem selected_limit (h : Distribution E) (hρ : 0 < ρ) (hw : 0 ≤ thick I ρ) :
    Tendsto (fun z : ℝ => weighted (selected a I ρ z) (fun v => log v.resPrime.val) / z)
      atTop (𝓝 (1/(Fintype.card Gal(E/ℚ):ℝ)*thick I ρ)) := by
  simp_rw [selected_mass]
  exact cut_limit a h I hρ hw

variable {b : ℝ} (m : Mesh b) {J : Type} [Fintype J] (φ : J → Gal(E/ℚ))

def chunk (i : J × ↥m.s) := selected (φ i.1) (m.band i.2) ρ s

theorem chunk_disjoint (hin : Function.Injective φ) (hρ : 1 ≤ ρ) (hs : 0 < s) :
    (Set.univ : Set (J × ↥m.s)).PairwiseDisjoint (chunk ρ s m φ) := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun v hi hj => hij ?_
  obtain ⟨hx,hx'⟩ := (selected_iff ..).mp hi
  obtain ⟨hy,hy'⟩ := (selected_iff ..).mp hj
  refine Prod.ext (hin (hx'.symm.trans hy')) ?_
  by_contra h
  exact disjoint_left.mp (cut_disjoint m hρ hs (mem_univ _) (mem_univ _) h) hx hy

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.selected_limit
#print axioms Erdos137.PrimeSplit.chunk_disjoint
