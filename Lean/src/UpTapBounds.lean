import UpTapFamily
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
variable {X : Type} {A : Env X} {ι : Type} [Fintype ι]

open Erdos364.Relative
namespace Family
variable {I' : ι → Type} [∀ i, Fintype (I' i)]
  (Y : ∀ i, Bundle K (I' i) A)
  {n : ℕ} (D' : Gal(K/ℚ) → Fin n → Band)
  (M : ∀ i, Gal(K/ℚ) → Fin n → Matrix (I' i) (I' i) K)
  {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hk : 0 < κ)

variable [Finite X] [Nonempty X]

theorem bound : ∃ C : ℝ, ∀ {n : ℕ} (D' : Gal(K/ℚ) → Fin n → Band)
    (M : ∀ i, Gal(K/ℚ) → Fin n → Matrix (I' i) (I' i) K)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i),
    (∀ i σ j (v : InfinitePlace K) k l, v (M i σ j k l) ≤ exp (-(d i * (D' σ j).hi))) →
    (rows Y D' M hd).Short C := by
  choose C hC using fun i => (Y i).bounded
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨B,?_⟩
  intro n D' M d hd h
  apply pack_short
  intro i j σ x
  refine (hC i D' (M i) (fun φ k => (D' φ k).hi * d i)
    (fun φ k => mul_nonneg (D' φ k).hi_pos.le (hd i)) ?_ j σ x).trans
    (mul_le_mul_of_nonneg_left (hB (Set.mem_range_self i)) (exp_pos _).le)
  intro φ k v l m
  rw [mul_comm]
  exact h i φ k v l m

theorem discount {L : ScaledModel v 0} [L.WindowLaws] :
    (((rows Y D' M hd).test hk).discount κ).read L ≤ (taps Y d).read L := by
  rw [total,map_sum]
  exact read_sum_le fun i => (Y i).reduced D' (M i) (hd i) hk

theorem local_flags [L.WindowLaws] (H : ∀ i, Matrix (I' i) (I' i) (𝓞 K))
    (w : ∀ i, I' i → ℝ)
    (h : ∀ i σ j, ∃ P : Matrix (I' i) (I' i) K, M i σ j = P * conjugate σ (H i) ∧
      ∀ k l u, (D' σ j).lo ≤ u → u ≤ (D' σ j).hi →
        v.abv (P k l) ≤ exp (u*w i l)) :
    ((rows Y D' M hd).test hk).read L ≤
    (∑ i, (Y i).rotated (H i) (w i)).read L := by
  rw [total]
  exact read_sum_le fun i => (Y i).in_flag D' (M i) (hd i) hk (H i) (w i) (h i)

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.bound
#print axioms Erdos137.Taps.Family.discount
#print axioms Erdos137.Taps.Family.local_flags
