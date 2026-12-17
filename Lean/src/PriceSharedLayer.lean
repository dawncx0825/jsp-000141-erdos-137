import PricePaced
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {α β γ J : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
  [Fintype J] [LinearOrder J] (s : Jets.Slot p K)
  (q : α → ℕ) (d : J → ℕ) (z : α → 𝓞 K)
  (R : α → β → K) (Y : α → β → 𝓞 K)
  (B : γ → β → 𝓞 K) (Z : J → β → 𝓞 K)
  {C : Matrix α J K} {x : J → α → K} (w : J → γ → K)

set_option maxHeartbeats 900000 in
theorem shared_jet_graph_cut (k : J → 𝓞 K) (hk : ∀ i, (k i:K) ≠ 0) (N : ℕ) (hq : ∀ i, q i ≤ N) (hd : ∀ i, d i ≤ N)
    (f : ℕ → K) (hf : ∀ j < N, f (j+1) ≠ 0)
    (hx : ∀ j < N, ExactCut q d (j+1) C (fun i => x i.val) ((f (j+1))^2))
    (hz : ∀ i, (z i:K) ≠ 0)
    (hl : ∀ i k, (Y i k:K) = (z i:K) * R i k)
    (he : ∀ j a, (k j:K) * (∑ i, x j i * R i a) =
      (Z j a:K) + (k j:K) * ∑ i, w j i * (B i a:K)) :
    ∃ lag : J → ℝ, ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
      (A : BProbe L I (fun _ => β → b.alphabet K)) (r : α → Form (b.alphabet K) β)
      (D : Band) (U : ℝ) (t v : J → ℝ), s.1 ≤ b.shifts → 2*N ≤ b.n → 0 ≤ U →
      D.hi * U ≤ b.energy → (∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U) →
      (∀ i, lag i ≤ D.lo * (v i - t i)) →
      (∀ i, (T.jet I s (d i) (Strip.rect b D (t i))).pull
        (literalRow T (modForm _ (Z i)).toAddMonoidHom) ≤ A) →
      (∀ j i, readsAt I A (v j) (r i - modForm _ (Y i))) →
      (∀ j i, w j i ≠ 0 → readsAt I A (v j) (modForm _ (B i))) →
      (pile T I q r s (Strip.rect b D U)).defect A ≤
        rowFee d t D U + D.width * (((∑ j ∈ range N, price (s.2 (f (j+1)))) +
           (∑ i, (d i:ℝ) * price (s.2 (k i:K))) -
          ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1) := by
  let X (j : J) (i : α) := (k j:K)*x j i
  let g (j : J) (i : γ) := (k j:K)*w j i
  have hs' (j b) : ∑ i, X j i * R i b = (Z j b:K) + ∑ i, g j i * (B i b:K) := by
    simp only [X,g,mul_assoc,← mul_sum]
    exact he j b
  obtain ⟨y,c,a,hy,hc,ha,hce⟩ := clear_graph R Y z X g Z B hz hl hs'
  have hcw (j i) : (c j i:K) * z i = ((y j:K) * k j) * x j i := by
    rw [hc,mul_assoc]
  refine ⟨fun i => d i * (price (s.2 (y i:K)) / (p.val:ℝ)^s.1),?_⟩
  intro ι u L b P T I A r D U t v hs hn hU hb ht hh hZ hY hB
  choose W hw heq using fun j => residual_read I A r Y B (c j) (a j)
    ((ht j).1.trans (ht j).2.1) (hY j) (fun i hi => hB j i (right_ne_zero_of_mul (ha j i hi))) (y j) (Z j) (hce j)
  refine jet_cut_final T I A q r d c y z (fun i => modForm _ (Z i)) W t v k hk hs hU hb
    N hn hq hd f hf hx hy hz hcw ht ?_ hZ hw heq
  intro i
  rw [Prism.w,P.ev_of]
  exact hh i

end
end Erdos137.Price
#print axioms Erdos137.Price.shared_jet_graph_cut

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {α β γ J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
  [Fintype J] [LinearOrder J] (s : Jets.Slot p K)
  (q : α → ℕ) (d : J → ℕ) (z : α → 𝓞 K)
  (R : α → β → K) (Y : γ → β → 𝓞 K) (a : α → γ)
  (Z : J → β → 𝓞 K)
  {C : Matrix α J K} {x : J → α → K} (w : J → β → K)

set_option maxHeartbeats 1000000 in
theorem shared_jet_pure_cut (k : J → 𝓞 K) (hk : ∀ i, (k i:K) ≠ 0) (N : ℕ) (hq : ∀ i, q i ≤ N) (hd : ∀ i, d i ≤ N)
    (f : ℕ → K) (hf : ∀ j < N, f (j+1) ≠ 0)
    (hx : ∀ j < N, ExactCut q d (j+1) C (fun i => x i.val) ((f (j+1))^2))
    (hz : ∀ i, (z i:K) ≠ 0)
    (hl : ∀ i k, (Y (a i) k:K) = (z i:K) * R i k)
    (he : ∀ j b, (k j:K)*(∑ i, x j i * R i b) = (Z j b:K) + (k j:K)*w j b) :
    ∃ lag : J → ℝ, ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
      (D : Band) (U : ℝ) (t v : J → ℝ) (δ : γ ⊕ β → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ β) → b.alphabet K)), s.1 ≤ b.shifts →
      2*N ≤ b.n → 0 ≤ U → D.hi * U ≤ b.energy → (∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U) →
      (∀ i, lag i ≤ D.lo * (v i - t i)) →
      gridTap I (p.val^b.n) Y δ ≤ A →
      (∀ i, (T.jet I s (d i) (Strip.rect b D (t i))).pull
        (literalRow T (modForm _ (rightPad (α:=γ) (Z i))).toAddMonoidHom) ≤ A) →
      (∀ j i, v j ≤ δ (.inl (a i))) →
      (∀ j i, w j i ≠ 0 → v j ≤ δ (.inr i)) →
      (pile T I q (fun i => LinearMap.proj (Sum.inl (a i) : γ ⊕ β)) s (Strip.rect b D U)).defect A ≤
        rowFee d t D U + D.width * (((∑ j ∈ range N, price (s.2 (f (j+1)))) +
           (∑ i, (d i:ℝ) * price (s.2 (k i:K))) -
          ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1) := by
  let B := fun k : β => pureMatrix Y (.inr k)
  let X := fun i => rightPad (α:=γ) (R i)
  let V := fun i => rightPad (α:=γ) (Y (a i))
  let E := fun j => rightPad (α:=γ) (Z j)
  have hl' (i k) : (V i k:K) = (z i:K)*X i k := by
    cases k with
    | inl _ => simp [V,X,rightPad]
    | inr k => exact hl i k
  have he' (j b) : (k j:K)*(∑ i, x j i * X i b) = (E j b:K) + (k j:K)*∑ i, w j i * (B i b:K) := by
    cases b with
    | inl _ => simp [E,X,B,grid_identity,rightPad]
    | inr k =>
      simp only [E,X,B,grid_identity,rightPad,Sum.elim_inr]
      rw [he,Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi.symm]
        simp
      · simp
  obtain ⟨lag,h⟩ := shared_jet_graph_cut s q d z X V B E w k hk N hq hd f hf hx hz hl' he'
  refine ⟨lag,?_⟩
  intro ι u L b P T I D U t v δ A hs hn hU hb ht hh hA hZ hY hB
  refine h T I A (fun i => LinearMap.proj (Sum.inl (a i) : γ ⊕ β))
    D U t v hs hn hU hb ht hh hZ ?_ ?_
  · exact fun j i => (grid_diff I _ Y δ (a i) (hY j i)).trans hA
  · exact fun j i hi => (reads_row I _ univ (pureMatrix Y) δ (mem_univ (Sum.inr i : γ ⊕ β)) (hB j i hi)).trans hA

end
end Erdos137.Price
#print axioms Erdos137.Price.shared_jet_pure_cut

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
  (s : Jets.Slot p K)
  (q : α → ℕ) (d : β → ℕ) (z : α → 𝓞 K)
  (Y : γ → β → 𝓞 K) (a : α → γ)
  (Z : β → β → 𝓞 K) (k : β → 𝓞 K)
  (o : β → ℕ) (fee : ℝ)

def SharedByLayer :=
  ∃ (N : ℕ) (lag : β → ℝ), ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
      (D : Band) (U : ℝ) (t v : β → ℝ) (δ : γ ⊕ β → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ β) → b.alphabet K)), s.1 ≤ b.shifts →
      2*N ≤ b.n → 0 ≤ U → D.hi * U ≤ b.energy → (∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U) →
      (∀ i, lag i ≤ D.lo * (v i - t i)) →
      gridTap I (p.val^b.n) Y δ ≤ A →
      (∀ i, (T.jet I s (d i) (Strip.rect b D (t i))).pull
        (literalRow T (modForm _ (rightPad (α:=γ) (Z i))).toAddMonoidHom) ≤ A) →
      (∀ j i, v j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → v j ≤ δ (.inr i)) →
      (pile T I q (fun i => LinearMap.proj (Sum.inl (a i) : γ ⊕ β)) s (Strip.rect b D U)).defect A ≤
        rowFee d t D U + D.width * ((fee + (∑ i, (d i:ℝ) * price (s.2 (k i:K))) -
          ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1)

variable [LinearOrder β] {C : Matrix α β K} {x : β → α → K}
theorem shared_by_layer (k₀ : ℕ) (R : α → β → K)
    (w : β → β → K) (hk : ∀ i, (k i:K) ≠ 0)
    (f : ℕ → K) (hf : ∀ j, 0 < j → f j ≠ 0)
    (hx : ∀ j, 0 < j → ExactCut q d j C (fun i => x i.val) ((f j)^2))
    (hz : ∀ i, (z i:K) ≠ 0)
    (hl : ∀ i k, (Y (a i) k:K) = (z i:K) * R i k)
    (he : ∀ j b, (k j:K)*(∑ i, x j i * R i b) = (Z j b:K) + (k j:K)*w j b)
    (ho : ∀ j i, w j i ≠ 0 → o i < o j)
    (hs : ∀ N, k₀ ≤ N → (∑ j ∈ range N, price (s.2 (f (j+1)))) = fee) :
    SharedByLayer s q d z Y a Z k o fee := by
  let N := max k₀ (max (univ.sup q) (univ.sup d))
  have hq (i : α) : q i ≤ N :=
    (le_sup (f:=q) (mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hd (i : β) : d i ≤ N :=
    (le_sup (f:=d) (mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨lag,h⟩ := shared_jet_pure_cut s q d z R Y a Z w k hk N hq hd f
    (fun j _ => hf _ (Nat.succ_pos j)) (fun j _ => hx _ (Nat.succ_pos j)) hz hl he
  refine ⟨N,lag,?_⟩
  intro ι u L b P T I D U t v δ A hs' hn hU hb ht hh hA hZ hY hB
  rw [← hs N (le_max_left _ _)]
  exact h T I D U t v δ A hs' hn hU hb ht hh hA hZ hY (fun j i hi => hB j i (ho j i hi))

end
end Erdos137.Price
#print axioms Erdos137.Price.shared_by_layer
