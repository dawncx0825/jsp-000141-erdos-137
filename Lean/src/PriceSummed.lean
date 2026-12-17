import PriceByLayer
import PriceCommonGain

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {E : Type}
  [Field E] [NumberField E] [IsGalois ℚ E]
  {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
  (v : FinPlace E) (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → β → ℕ) (z : α → 𝓞 E)
  (Y : γ → β → 𝓞 E) (a : α → γ)
  (Z : Branch E r → β → β → 𝓞 E) (k : Branch E r → β → 𝓞 E)
  (o : β → ℕ) (fee : Branch E r → ℝ)

def sources {b : Budget v.resPrime} (a : α → γ) (β : Type) :=
  fun i => (LinearMap.proj (Sum.inl (a i) : γ ⊕ β) : Form (b.alphabet E) (γ ⊕ β))

theorem all_le {b : Budget v.resPrime} {P : Prism v.resPrime E} (T : Jets.Frame L P b)
    (I : Sector) (D : Band) (U : ℝ) :
    actualRegister v T I V r X t (sources v (b:=b) a β) D U ≤
      univ.sup (fun c : Branch E r => pile T I (fun i => marks v r X t (V i) c)
        (sources v (b:=b) a β) (realSlot v c) (Strip.rect b D U)) := by
  simp only [actualRegister,register,assembled,pull_finset_sup,pile,rowJet]
  refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  refine Finset.le_sup_of_le (mem_univ j) (Finset.le_sup_of_le (mem_univ i) ?_)
  simp only [pull_pull]
  exact le_rfl

def accountLayer (D : Band) (U : ℝ) (τ : β → ℝ) (c : Branch E r) :=
  rowFee (d c) τ D U + D.width * ((fee c + (∑ i, (d c i:ℝ) * price (slotMap v c.2 (k c i:E))) -
    ∑ i, (marks v r X t (V i) c:ℝ) * price (slotMap v c.2 (z i:E))) / (v.resPrime.val:ℝ)^c.1.val)

def Together (L : Series u) :=
  ∃ (N : ℕ) (lag : β → ℝ), ∀ {b : Budget v.resPrime} {P : Prism v.resPrime E}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (U : ℝ)
      (τ ν : β → ℝ) (δ : γ ⊕ β → ℝ) (A : BProbe L I (fun _ => (γ ⊕ β) → b.alphabet E)),
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ U → D.hi * U ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ U) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
      (∀ c i, rowJet T I (realSlot v c) (d c i) (Strip.rect b D (τ i))
        (modForm _ (rightPad (α:=γ) (Z c i))) ≤ A) →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      (actualRegister v T I V r X t (sources v (b:=b) a β) D U).defect A ≤
        ∑ c, accountLayer v V r X t d z k fee D U τ c

theorem together (h : ∀ c, ByLayer (realSlot v c) (fun i => marks v r X t (V i) c)
    (d c) z Y a (Z c) (k c) o (fee c) L) :
    Together v V r X t d z Y a Z k o fee L := by
  unfold ByLayer at h
  choose N lag hh using h
  refine ⟨univ.sup N,fun i => ∑ c, max 0 (lag c i),?_⟩
  intro b P T I D U τ ν δ A hr hn hu hb ht hl ha hz hy ho
  refine (defect_mono (all_le v V r X t a T I D U)
    (Finset.sup_const_le (s:=(univ : Finset (Branch E r))) (a:=A))).trans ?_
  refine (defect_finset_sup _ _ _).trans (sum_le_sum fun c _ => ?_)
  have h₁ : (realSlot v c).1 ≤ b.shifts := (Nat.le_of_lt_succ c.1.isLt).trans hr
  have h₂ : 2*N c ≤ b.n := (Nat.mul_le_mul_left _ (le_sup (f:=N) (mem_univ c))).trans hn
  have h₃ (i) : lag c i ≤ D.lo * (ν i-τ i) :=
    (le_max_right 0 _).trans ((single_le_sum (f:=fun c => max 0 (lag c i))
      (fun _ _ => le_max_left _ _) (mem_univ c)).trans (hl i))
  exact hh c T I D U τ ν δ A h₁ h₂ hu hb ht h₃ ha (hz c) hy ho

end
end Erdos137.Price
#print axioms Erdos137.Price.together
