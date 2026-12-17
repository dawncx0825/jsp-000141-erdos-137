import UpPolarInput
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b)
  {X : Type} [Finite X] [Nonempty X] {A₀ : Env X}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
  {κ H : ℝ} {B D : Band} (C : Chart b κ B H)
  {t d e m : ℝ}


open Erdos137.Scalar.Frame.Clear
variable {n : ℕ} {o : ℝ} {r : ℕ → ℝ} {k : ℕ} {i : Fin n}
  {J : Fin n → Fin n → 𝓞 K} {a : Fin n → 𝓞 K}
  {σ : Type} [Fintype σ] [Nonempty σ] {u₀ : σ} {F R : σ → Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))



variable {S : Type} [Field S] [Finite S] (π : 𝓞 K →+* S)
  (M R₀ : Matrix (Fin n) (Fin n) (𝓞 K))


variable {Φ Ψ M R₀}
variable (h : Tested Φ Ψ M R₀ (F u₀) (R u₀) V c o r)
    {I : Type} [PartialOrder I] (f : I → Y → 𝓞 K) (j : Fin n → I)
    (hj : StrictAnti j) (he : ∀ i, Ψ (basis i) = f (j i))

variable [IsGalois ℚ K]

include h hj he in
theorem Tested.jet_all (hd : DepthRange o H r)
    (ht₀ : mid o r + (Fintype.card σ:ℝ)⁻¹ * (r 0/2) ≤ t) (hD : D ≤ B)
    (s : Jets.Slot p K) (hs : s.1 ≤ b.shifts) (q : Fin n → ℕ) (N : ℕ)
    (ha : R₀.det ≠ 0) (hM : IsUnit M)
    {G : ℝ} (hG : 1 ≤ G)
    (hu : ∀ i (v : K →ₐ[ℚ] ℂ) j, ‖v ((R₀*M) i j:K)‖ ≤ G)
    (hB : (2*G)^(3^n*Module.finrank ℚ K) < p.val)
    (hm : ∀ W : World L, ∀ x, W.Sees (F u₀) x → ∀ j, 0 < q j → 2*q j ≤ b.n ∧
      actual T W c s (C.rect D (o+r 0)) (q j) (fun t z => Φ (basis j) (x t z).1)) :
    ∃ Δ : Fin n → ℕ → ℝ,
      (∀ i l, 0 ≤ Δ i l ∧ mid o r + Δ i l ≤ t) ∧
      (∑ i, ∑ l ∈ range N, Δ i l) =
        ∑ i, bonus σ r 0 i * pivotSum M (selectors K q) N i ∧
      ∀ i l, Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
        (∀ m < j i, W.HasTapMod c t 0 (fun l w => f m (x l w))) →
        actual T W c s (C.rect D (mid o r + Δ i l)) (l+1)
          (fun l w => f (j i) (x l w))) := by
  obtain ⟨a,k,hk,ht⟩ := match_layers R₀ M h.lower ha hM q N r hd.order hd.nonneg
    hG hu p.property hB b.n
  have hb (i l) : mid o r + bonus σ r (k l i) i ≤ t :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hk l i).2.2.2.2 (by positivity))) ht₀
  refine ⟨fun i l => bonus σ r (k l i) i,fun i l => ⟨(hd.bonus_le (hk l i).2.1 σ).1,hb i l⟩,?_,?_⟩
  · unfold bonus heightGain
    rw [sum_comm]
    simp only [← mul_sum]
    rw [ht]
    simp only [mul_assoc,div_mul_eq_mul_div,← mul_sum,← sum_div]
  intro i l
  refine jet_to_input T C Ψ f j hj he s (l+1) (hk l i).1 (h.blank _)
    (add_nonneg hd.middle.1 (hd.bonus_le (hk l i).2.1 σ).1) (hb i l)
    (h.layer T C hd hD s hs (hk l i) ?_)
  intro W x hx z hz
  exact hm W x hx z (lt_of_lt_of_le (Nat.succ_pos _) hz)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Tested.jet_all

