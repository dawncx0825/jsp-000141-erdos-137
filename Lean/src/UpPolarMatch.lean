import UpPolarEliminate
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

def increase (j : Fin n) :=
  (finrank K (↥(fieldSpan S ⊓ fieldSpan (initial A (j.val+1)))):ℝ) -
    finrank K (↥(fieldSpan S ⊓ fieldSpan (initial A j.val)))

def Match (d : ℕ → ℝ) (p L : ℕ) (i : Fin n) (a : Fin n → 𝓞 K) (k : ℕ) :=
  retained i a ∧ k ≤ i.val+1 ∧
    (∃ x ∈ span (𝓞 K) (S ∪ initial A k), ∃ z, combine A a = x + (p:𝓞 K)^L • z) ∧
    0 ≤ (d k - d (i.val+1)) / 2 ∧ (d k - d (i.val+1)) / 2 ≤ d 0 / 2

variable [IsGalois ℚ K]
include hT in
theorem integral_match (d : ℕ → ℝ) (hd : Antitone d) (hn : ∀ i, 0 ≤ d i)
    {B : ℝ} (hb : 1 ≤ B)
    (hm : ∀ i (v : K →ₐ[ℚ] ℂ) j, ‖v (A i j:K)‖ ≤ B)
    (hs : ∀ x ∈ S, ∀ (v : K →ₐ[ℚ] ℂ) j, ‖v (x j:K)‖ ≤ B)
    {p : ℕ} (hp : p.Prime)
    (hB : (2*B)^(3^n*finrank ℚ K) < p) (L : ℕ) :
    ∃ (a : Fin n → Fin n → 𝓞 K) (k : Fin n → ℕ),
      (∀ i, Match A S d p L i (a i) (k i)) ∧
      (∑ i, (d (k i)-d (i.val+1))/2) =
        (∑ j, (d 0 - d (j.val+1)) * increase A S j)/2 := by
  let V := coefficient T S
  obtain ⟨f,w,_,hw,hsum⟩ := simultaneous V d hd hn
  have h (i : Fin n) : ∃ a, Match A S d p L i a (birth V i) := by
    have hx := first_span T A hT S i (birth V i) ⟨f i,(hw i).2.1,(hw i).1⟩
    have he := Clear.reduce _ _ hx hb (by
      rintro _ ((hx|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)
      · exact hs _ hx
      · exact hm j
      · exact hm j) hp (by simpa using hB) L
    obtain ⟨a,ha,he'⟩ := eliminate A (S ∪ initial A (birth V i)) i p L he
    refine ⟨a,ha,birth_le V i,he',?_⟩
    rw [← (hw i).2.2.1]
    exact (hw i).2.2.2.2.2
  choose a ha using h
  refine ⟨a,birth V,ha,?_⟩
  have hw' : w = fun i => d (birth V i) := funext fun i => (hw i).2.2.1
  rw [hw'] at hsum
  refine hsum.trans ?_
  unfold increase V
  simp_rw [ordered_dim T A hT]
  rw [Fin.sum_univ_eq_sum_range (fun j => (d 0-d (j+1)) *
    ((finrank K (↥(fieldSpan S ⊓ fieldSpan (initial A (j+1)))):ℝ) -
    finrank K (↥(fieldSpan S ⊓ fieldSpan (initial A j)))))]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.integral_match
