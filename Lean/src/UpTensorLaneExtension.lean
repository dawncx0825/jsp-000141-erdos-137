import UpTensorLaneBill
import UpTensorExtension

namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section

variable {P : Type} [Fintype P] {n : ℕ} [NeZero n]

theorem inserted_depth (D : ℝ) (p : P) (u v : P → Fin n → ℝ)
    (h : Fin n → ℝ) (hz : ∀ j, u p j = 0) (hh : v p = h)
    (he : ∀ q, q ≠ p → v q = u q) :
    depth D v = fun w => depth D u w + h (w p) := by
  funext w
  have hoff : (∑ q ∈ univ.erase p, v q (w q)) = ∑ q ∈ univ.erase p, u q (w q) := by
    refine sum_congr rfl fun q hq => ?_
    rw [he q (mem_erase.mp hq).1]
  unfold depth
  rw [← sum_erase_add _ (fun q => v q (w q)) (mem_univ p),
      ← sum_erase_add _ (fun q => u q (w q)) (mem_univ p),hoff,hh,hz,add_zero,add_assoc]

variable {K Y α β L U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    [Fintype Y] [Nonempty Y] [Fintype L] [Nonempty L] {b : ℕ}

local notation "widths" => (fun _ : P => n)

/-- A single child edge serves the entire prefix average. Both its tests
have the same prior at each prefix. An additive error is allowed in
identifying the target increment with the reindexed tests. -/
theorem extension_of_lanes
    (child : ℕ → U → U → U → Prop) (step : U → P → Fin n → ℝ)
    (rates : U → L → (P → Fin n) → ℝ)
    (costs : U → L → ((P → Fin n) → ℝ) → ℝ)
    (D : ℝ) (i : ℕ) (x y z : U) (edge : child i x y z)
    (p : P) (t : Fin n) (h : Fin n → ℝ)
    (hz : ∀ j, step y p j = 0) (hh : step z p = h)
    (he : ∀ q, q ≠ p → step z q = step y q)
    (M M₀ : P → Matrix (Fin n) (Fin n) (𝓞 K))
    (hm : ∀ q, IsUnit (M q)) (hm₀ : ∀ q, IsUnit (M₀ q))
    (heq : ∀ q, q ≠ p → M q = M₀ q)
    (R : Ledger K P α β widths) (N : ℕ)
    (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → P → Fin n → ℝ)
    (hr : ∀ σ, 0 < r σ) (hs : ∀ σ q a, 0 < S σ q a)
    (hq : ∀ u ∈ R.U, ∀ a ∈ R.slots u, ∀ l, R.q u a l ≤ N)
    (k : L → ℕ) (c : Fin b → Cut) (A : Env Y)
    (Φ : Fin b → ((P → Fin n) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
    (ha : ∀ u j, A.Typed (c u).J (datum (m:=widths) (Φ u) j))
    (T : L → Test K A) (W : WindowPrice.System K)
    (base : L → ℝ) {ω : ℝ} (hb : 0 < b) (hw : 0 < ω)
    (hy : ∀ l, rates y l = expected (m:=widths) M₀ R N r S (k l))
    (hz' : ∀ l, rates z l = expected (m:=widths) M R N r S (k l))
    (fy : ∀ l, costs y l = measured (m:=widths) M₀ c Φ ha (T l) W ω (base l))
    (fz : ∀ l, costs z l = measured (m:=widths) M c Φ ha (T l) W ω (base l))
    (Δ : L → ℝ) {ε : ℝ}
    (hΔ : ∀ l,
      let scale := (b:ℝ)*ω*Fintype.card (OtherWords (m:=widths) p t)
      Δ l ≤ W.C.cost (laneTest (m:=widths) p t M c Φ ha (T l) D (step y) h) / scale -
        W.C.cost (laneTest (m:=widths) p t M₀ c Φ ha (T l) D (step y) 0) / scale -
        mainBill h (fun j => offsetPrice (m:=widths) M R N r S p (k l) +
          ∑ σ, gamma (m:=widths) M S σ p j) (localJet (m:=widths) M R N p) + ε) :
    Extension child step rates costs D i x ε Δ := by
  refine ⟨y,z,edge,expect_le univ_nonempty fun l _ => ?_⟩
  have hc := lane_discrepancy (m:=widths) p t M c Φ ha (T l) W D (step y) R N r S
    hb hw (base l) hz h (k l) M₀ hm hm₀ hr hs hq heq
  rw [Fintype.card_fin,inserted_depth D p (step y) (step z) h hz hh he,
      hy l,hz' l,fy l,fz l,sub_le_iff_le_add,add_comm ε]
  dsimp only [priorDepth] at hc
  unfold depth
  refine (hΔ l).trans_eq ?_
  exact congrArg (fun v : ℝ => v + ε) hc

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.inserted_depth
#print axioms Erdos137.Calibration.extension_of_lanes
