import PriceCutProof
import PriceOut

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

variable {U : ℝ} (Z W : J → Form (b.alphabet K) β) (t v : J → ℝ)

def rowFee (D : Band) (U : ℝ) := ∑ i, (d i:ℝ) * (D.len * (U - t i))

theorem out_defect (hs : s.1 ≤ b.shifts)
    (hd : ∀ i, 2*d i ≤ b.n) (hb : D.hi * U ≤ b.energy)
    (hy : ∀ i, (y i:K) ≠ 0)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U)
    (hh : ∀ i, d i * P.w s (P.of (y i)) ≤ D.lo * (v i-t i))
    (hZ : ∀ i, (tap (t i) : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => (Z i).toAddMonoidHom) ≤ A)
    (hW : ∀ i, (tap (v i) : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => (W i).toAddMonoidHom) ≤ A)
    (he : ∀ i a, mixO r (c i) a = modO _ (y i) * Z i a + W i a) :
    (pile T I d (fun l => mixO r (c l)) s (Strip.rect b D U)).defect A ≤
      rowFee d t D U - D.width * ((∑ i, (d i:ℝ) * price (s.2 (y i:K))) / (p.val:ℝ)^s.1) := by
  unfold pile rowFee
  refine (defect_mono le_rfl (Finset.sup_const_le (s:=(univ : Finset J)) (a:=A))).trans ?_
  refine (defect_finset_sup _ _ _).trans ?_
  rw [sum_div,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨ht₀,ht₁,ht₂⟩ := ht i
  rw [mul_div_assoc]
  exact residual_row T I A (mixO r (c i)) (Z i) (W i) (y i) ht₀ ht₁ ht₂ hs (hd i) hb
    (hy i) (hh i) (hZ i) (hW i) (he i)

set_option maxHeartbeats 800000 in
theorem cut_final (hs : s.1 ≤ b.shifts) (hU : 0 ≤ U) (hb : D.hi * U ≤ b.energy)
    (N : ℕ) (hn : 2*N ≤ b.n) (hq : ∀ i, q i ≤ N) (hd : ∀ i, d i ≤ N)
    (f : ℕ → K) (hf : ∀ j < N, f (j+1) ≠ 0)
    (hx : ∀ j < N, ExactCut q d (j+1) C (fun i => x i.val) ((f (j+1))^2))
    (hy : ∀ i, (y i:K) ≠ 0) (hz : ∀ i, (z i:K) ≠ 0)
    (hc : ∀ j i, (c j i:K) * z i = (y j:K) * x j i)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U)
    (hh : ∀ i, d i * P.w s (P.of (y i)) ≤ D.lo * (v i-t i))
    (hZ : ∀ i, (tap (t i) : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => (Z i).toAddMonoidHom) ≤ A)
    (hW : ∀ i, (tap (v i) : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => (W i).toAddMonoidHom) ≤ A)
    (he : ∀ i a, mixO r (c i) a = modO _ (y i) * Z i a + W i a) :
    (pile T I q r s (Strip.rect b D U)).defect A ≤
      rowFee d t D U + D.width * (((∑ j ∈ range N, price (s.2 (f (j+1)))) -
        ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1) := by
  have hm (i) : 2*d i ≤ b.n := (Nat.mul_le_mul_left _ (hd i)).trans hn
  have h₁ := cut_defect T I q r d c y z hs (Strip.rect_flat hU hb).onBand N hn hq hd
    f hf hx hy hz hc
  have h₂ := out_defect T I A r d c y Z W t v hs hm hb hy ht hh hZ hW he
  refine (defect_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.cut_final
