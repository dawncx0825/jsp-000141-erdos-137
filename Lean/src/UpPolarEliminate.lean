import UpPolarFirst
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Clear
open Finset Submodule Module NumberField
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (T : (Fin n → K) ≃ₗ[K] (Fin n → K))
  (A : Fin n → Fin n → 𝓞 K)
  (hT : ∀ i, T (Pi.single i (1:K)) = liftRows (algebraMap (𝓞 K) K) (A i))
  (S : Set (Fin n → 𝓞 K))

def combine : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Fin n → 𝓞 K) :=
  ∑ i, (LinearMap.proj i).smulRight (A i)

omit [NumberField K] in
theorem combine_eq (x : Fin n → 𝓞 K) : combine A x = ∑ j, x j • A j := by
  simp [combine,LinearMap.sum_apply]

omit [NumberField K] in
theorem combine_one (i : Fin n) : combine A (Pi.single i 1) = A i := by
  rw [combine_eq,sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  simp

omit [NumberField K] in
theorem later_span (i : Fin n) {x : Fin n → 𝓞 K}
    (hx : x ∈ span (𝓞 K) (later A i)) :
    ∃ y, (∀ j ≤ i, y j = 0) ∧ combine A y = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    exact ⟨Pi.single j 1,fun k hk => Pi.single_eq_of_ne (ne_of_lt (lt_of_le_of_lt hk hj)) _,
      combine_one A j⟩
  | zero => exact ⟨0, fun _ _ => rfl, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨a+b,fun j hj => by simp [ha j hj,hb j hj],map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨c • a, fun j hj => by simp [ha j hj],map_smul _ _ _⟩

def retained (i : Fin n) (a : Fin n → 𝓞 K) :=
  a i = 1 ∧ ∀ j, j < i → a j = 0

omit [NumberField K] in
theorem eliminate (i : Fin n) (p L : ℕ)
    (h : ∃ x ∈ span (𝓞 K) (S ∪ later A i), ∃ z, A i = x + (p:𝓞 K)^L • z) :
    ∃ a, retained i a ∧ ∃ x ∈ span (𝓞 K) S, ∃ z, combine A a = x + (p:𝓞 K)^L • z := by
  obtain ⟨x,hx,z,hz⟩ := h
  rw [span_union] at hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,hw,rfl⟩ := later_span A i hv
  refine ⟨Pi.single i 1 - w,⟨by simp [hw i le_rfl],?_⟩,u,hu,z,?_⟩
  · intro j hj
    simp [Pi.single_eq_of_ne hj.ne,hw j hj.le]
  rw [map_sub,combine_one,hz]
  abel
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.eliminate
