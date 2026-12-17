import PriceJoint

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} (P : Prism p K)
  {α : Type} (S : Finset α) (σ : α → Jets.Slot p K) (m : α → ℕ)

def interaction (i j : α) :=
  (m i:ℝ) * (P.w (σ i) (P.eta (σ j)) * m j)

def pairs := (∑ i ∈ S, ∑ j ∈ S, interaction P σ m i j)/2

theorem pairs_pos : 0 ≤ pairs P S σ m :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (P.w_nonneg ..) (Nat.cast_nonneg _))) (by norm_num)

variable {S} in
theorem pairs_insert [DecidableEq α] {x : α} (hx : x ∉ S) :
    pairs P (insert x S) σ m = pairs P S σ m + toll P S σ m (P.eta (σ x)^m x) := by
  have h₁ (i : α) : interaction P σ m x i = interaction P σ m i x := by
    rw [interaction,interaction,prism_swap]
    ring
  have h₂ : interaction P σ m x x = 0 := by simp [interaction,Prism.w]
  have h₃ : toll P S σ m (P.eta (σ x)^m x) = ∑ i ∈ S, interaction P σ m i x := by
    rw [toll]
    refine sum_congr rfl fun i _ => ?_
    rw [P.w_pow,interaction,mul_comm (m x:ℝ)]
  have h₄ (i : α) (hi : i ∈ S) :
      (∑ j ∈ insert x S, interaction P σ m i j) =
        interaction P σ m i x + ∑ j ∈ S, interaction P σ m i j := sum_insert hx
  rw [pairs,pairs,h₃,sum_insert hx,sum_insert hx,h₂,sum_congr rfl h₄,sum_add_distrib,
    sum_congr (s₁:=S) rfl (fun i _ => h₁ i)]
  ring

variable {P S σ m} (T : Frame L P b) (I : Sector) {g : Strip b} {D : Band}

theorem assembled_cap (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*m i ≤ b.n)
    (hm : ∀ i ∈ S, 0 < m i) (hi : Set.InjOn σ S) (hg : g.High D (pairs P S σ m)) :
    (assembled T I S σ m g).cap = massOrder S m * g.area - D.width * pairs P S σ m := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => simp [assembled,pairs,massOrder]
  | @insert x S hx ih =>
    have sub := subset_insert x S
    have mx := mem_insert_self x S
    have shifts := fun i h => hs i (sub h)
    have orders := fun i h => hj i (sub h)
    have positive := fun i h => hm i (sub h)
    have rec' f := @ih f shifts orders positive (hi.mono sub)
    have nz i (h : i ∈ S) : P.ev (σ i) (P.eta (σ x)^m x) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne fun he => hx (hi (sub h) mx he ▸ h))
    rw [pairs_insert P σ m hx] at hg ⊢
    rw [peel_order T I (hs x mx) (hj x mx),Coeff.cap_star,
      loss_high T I shifts orders positive (pairs_pos P S σ m) rec' nz hg,
      rec' _ (hg.mono (le_add_of_nonneg_right (toll_pos ..))),
      massOrder,massOrder,sum_insert hx]
    ring

theorem assembled_star_cap (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hj : ∀ i ∈ S, 2*m i ≤ b.n) (hm : ∀ i ∈ S, 0 < m i) (hi : Set.InjOn σ S)
    {a : P.R} (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D (pairs P S σ m + toll P S σ m a)) :
    (T.C.star a (assembled T I S σ m g)).cap =
      massOrder S m * g.area - D.width * (pairs P S σ m + toll P S σ m a) := by
  rw [Coeff.cap_star,loss_high T I hs hj hm (pairs_pos ..) (fun _ => assembled_cap T I hs hj hm hi)
      ha hg,assembled_cap T I hs hj hm hi (hg.mono (le_add_of_nonneg_right (toll_pos ..))),
    mul_add,sub_add_eq_sub_sub]

end
end Erdos137.Price
#print axioms Erdos137.Price.assembled_star_cap
