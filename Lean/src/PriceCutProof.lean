import PriceCutLift

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

open Scalar
variable {α β : Type} [Fintype α] [DecidableEq α] [Finite β]
    (A : BProbe L I (fun _ => β → b.alphabet K))
    (q : α → ℕ) (r : α → Form (b.alphabet K) β)

open Erdos137.Scalar.Frame
variable {J : Type} [Fintype J] [LinearOrder J] (d : J → ℕ)
    (c : J → α → 𝓞 K) (y : J → 𝓞 K) (z : α → 𝓞 K)
    {C : Matrix α J K} {x : J → α → K}

theorem count_rows {Z : ℕ} (q : α → ℕ) (h : ∀ i, q i ≤ Z)
    (g : α → ℝ) :
    (∑ k ∈ range Z, ∑ i : Live q (k+1), g i.val) = ∑ i, (q i:ℝ) * g i := by
  have he (k : ℕ) :
      (∑ i : Live q (k+1), g i.val) = ∑ i, if k < q i then g i else 0 := by
    rw [← sum_filter]
    exact (Finset.sum_subtype (p:=fun i : α => k+1 ≤ q i)
      (univ.filter (fun i => k < q i)) (fun i => by simp) g).symm
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show ((range Z).filter (fun k => k < q i)) = range (q i) by
    ext k
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun hk => hk.trans_le (h i))]
  rw [sum_const,card_range,nsmul_eq_mul]

set_option maxHeartbeats 900000 in
theorem cut_defect (hs : s.1 ≤ b.shifts) (hg : g.On D)
    (N : ℕ) (hn : 2*N ≤ b.n) (hq : ∀ i, q i ≤ N) (hd : ∀ i, d i ≤ N)
    (f : ℕ → K) (hf : ∀ j < N, f (j+1) ≠ 0)
    (hx : ∀ j < N, ExactCut q d (j+1) C (fun i => x i.val) ((f (j+1))^2))
    (hy : ∀ i, (y i:K) ≠ 0) (hz : ∀ i, (z i:K) ≠ 0)
    (hc : ∀ j i, (c j i:K) * z i = (y j:K) * x j i) :
    (pile T I q r s g).defect (pile T I d (fun l => mixO r (c l)) s g) ≤
      D.width * (((∑ i, (d i:ℝ) * price (s.2 (y i:K))) +
      (∑ j ∈ range N, price (s.2 (f (j+1)))) - ∑ i, (q i:ℝ) * price (s.2 (z i:K))) /
      (p.val:ℝ)^s.1) := by
  have hh (i) : 2*d i ≤ b.n := (Nat.mul_le_mul_left _ (hd i)).trans hn
  choose! M hM using fun j hj =>
    side_matrix T I q r d c y z (g:=g) hs hh (hf j hj) (hx j hj) hy hz hc
  let W : ∀ j, Matrix (Live q j) (Live q j) (𝓞 K)
    | 0 => 0
    | j+1 => M j
  refine (pile_defect T I _ q r hs hg N hn hq W (fun j hj => (hM j hj).1)
    (fun j hj => (hM j hj).2.1)).trans_eq ?_
  rw [← mul_sum,← sum_div]
  congr 2
  rw [← count_rows d hd (fun i => price (s.2 (y i:K))),
    ← count_rows q hq (fun i => price (s.2 (z i:K))),← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun j hj => (hM j (mem_range.mp hj)).2.2

end
end Erdos137.Price
#print axioms Erdos137.Price.cut_defect
