import PricePriorEntry
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E Y : Type} [Field E] [NumberField E] [Finite Y] [Nonempty Y]
  {B : Env Y} {v : FinPlace E} {κ : ℝ} {I : Sector} {X : ℝ}
  [IsGalois ℚ E] {M Z G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
  {α : Type} [Fintype α] {V U : α → Actual E} {fee : α → ℝ}
  {D : ∀ i, LeafData hζ X Z G (V i) (fee i)}

omit [IsGalois ℚ E] in
theorem WarmUB.join {β : Type} [Fintype β] {T : Test E B}
    {A : β → Test E B} {d : β → ℝ} (h : ∀ i, WarmUB v κ (T + A i) T (d i)) :
    WarmUB v κ (T + ∑ i, A i) T (∑ i, d i) := by
  intro L
  have h₁ (i) := h i L
  simp only [Test.read_add] at h₁
  have hh := Read.ub_finset_sup (d:=univ) fun i _ => (h₁ i).mono le_sup_right le_rfl
  have he := (hh.mono le_rfl (Finset.sup_le fun i _ => le_rfl)).sup_left (T.read L)
  rw [sup_idem] at he
  rw [Test.read_add,Test.read_sum,map_sum]
  exact he

variable (A : Arrangement hζ V U fee D) {P : Prism v.resPrime E}

set_option maxHeartbeats 1200000 in
theorem prior_entries (hP : P.Lifts)
    (hc : ∀ i g y, 0 < y → (cutVal X g y (V i) : ℝ) = observe X (V i) g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k N : ℕ), [NeZero N] → v.resPrime.val^k ∣ N →
    ∀ t : ℝ, C*(1+k*log v.resPrime.val) ≤ t →
    ∀ {κ : ℝ} (hk : 0 < κ) {Y β : Type} [Finite Y] [Nonempty Y] [Fintype β]
      {B : Env Y} {I : Sector} {x : β → α → Y → 𝓞 E}
      (hx : ∀ j i, B.Typed I (x j i)) (T : Test E B),
    (∀ L : ScaledModel v κ, ∀ W : World L.series, ∀ y, W.Sees (T.read L) y →
      ∀ j i g e, 0 < A.orders i g e →
        Emits L W g⁻¹ I ((A.m.band e).scale κ hk) (A.orders i g e) t
          (fun n w => x j i (y n w))) →
    WarmUB v κ (T + ∑ j, ∑ i, typedPrefix (hx j i) t N) T
      (Fintype.card β * I.mass * (Fintype.card α * (t * log (Nat.card (ModO E N))) -
        (∑ i, (packet hζ 1 X (V i)).R) * (k * log v.resPrime.val))) := by
  choose C hC h using fun i => prior_entry A hP i (hc i)
  have hn i (_ : i ∈ univ) := hC i
  refine ⟨_,sum_nonneg hn,?_⟩
  intro k N _ hN t h₀ κ hk Y β _ _ _ B I x hx T hy
  have ht (i) : C i * (1+k*log v.resPrime.val) ≤ t :=
    (mul_le_mul_of_nonneg_right (single_le_sum hn (mem_univ i)) (add_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le))))).trans h₀
  have hh := WarmUB.join fun j => WarmUB.join fun i =>
    h i k N hN t (ht i) hk (hx j i) T (fun L W y hY => hy L W y hY j i)
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at hh
  convert hh using 1
  ring
end
end Erdos137.Price
#print axioms Erdos137.Price.prior_entries
