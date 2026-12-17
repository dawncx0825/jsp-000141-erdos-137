import PriceDelta
import PriceWalk

namespace Erdos137.Relative
open NumberField Erdos364.Relative Finset Module Real Scalar
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} {S : Selected v D z f}
  {χ : ℂ_[v.resPrime]} {w : ℝ} (B : ∀ i, Wave S χ w i) (t : ℝ) (m : ℕ)
  [LinearOrder (Branch E ((emb v 1).comp (algebraMap F E)))]
  (X : ∀ σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
  (Y : ∀ σ, FullTurn (B m).B D.A (activePast B t m) σ 1)

def bandRow (n : ℕ) (q : E) :=
  let p := (v.resPrime.val:ℝ)
  let a := ∑ σ, ((X σ).raw n + index n * rowDelta v q)
  let b := ∑ σ, ((Y σ).raw n + index n * rowDelta v q)
  mixedRate (fun _ => a) (fun _ => a+b) (t/p^m) / p^m

variable [FiniteDimensional F E]

theorem row_raw (X₀ : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
    (Y₀ : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1) (n : ℕ) (q : E) :
    (∑ m ∈ range 4, bandRow B t m (X₀ m) (Y₀ m) n q) =
      (∑ m ∈ range 4, bandRaw B t m (X₀ m) (Y₀ m) n) +
        index n * finrank F E * rowRate v q t := by
  rw [rowRate,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold bandRow bandRaw
  dsimp only
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,fiber_card,nsmul_eq_mul]
  simp only [mixedRate,Set.indicator]
  split_ifs <;> ring

variable [IsGalois ℚ E] {K : Type} [Field K] [NumberField K]
  [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {I : Type} [Fintype I] (V U : I → Price.Actual E)
  {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2) (S)

include hr hF hm hg hu in
theorem Selected.row_realized (n : ℕ) (he : Even n) {L : ℕ} (hl : 3 ≤ L)
    {Z : ℝ} (hz : 9 ≤ Z) (T t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) (q : E) :
    ∃ (w : ℝ) (χ : ℂ_[v.resPrime]) (B : ∀ m, Wave S χ w m)
      (X : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
      (Y : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1)
      (R : Price.Refill v hl F Z n t)
      (A : ∀ i, Price.Walk v L T t (V i)) (C : ∀ i, Price.Walk v L T t (U i)),
      f.w/t < w ∧ w < f.w/t+ε ∧ ‖χ‖ = exp (-w) ∧
      S.realRate hζ V U Z T n L t + index n * finrank F E * rowRate v q t - ε ≤
        (∑ m ∈ range 4, bandRow B t m (X m) (Y m) n q) + ((n:ℝ)+1)*R.cost D.Q +
          ∑ i, ((C i).cost D.Q - (A i).cost D.Q) := by
  obtain ⟨w,χ,B,X,Y,R,hw,hw',hχ,h⟩ := S.realized hr hF n he hl hz t ε ht hε
  obtain ⟨A,C,hac⟩ := Price.actual_excess hζ hm hg hu v D.Q L T t V U
  refine ⟨w,χ,B,X,Y,R,A,C,hw,hw',hχ,?_⟩
  rw [row_raw,hac,Selected.realRate]
  linarith only [h]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Selected.row_realized
