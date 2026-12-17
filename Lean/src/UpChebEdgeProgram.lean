import UpChebEdgeRounded

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal Erdos137.Scalar.Frame
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open OAI.NumberTheory.Beal.Jets Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section

variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))
set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card ((I₀) ⊕ C₀)
local notation "r₂" => (rk+rk)
local notation "r₄" => (r₂+r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N:=Coordinates n J) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E:ℝ)

variable (D₀ : ℝ) (J₀ : Grid G σ t)
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)
  (p : Fin G) (s : σ)

local notation "C" => marked A e D₀ J₀ r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))

set_option maxHeartbeats 1800000
variable {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
  [Fintype Λ] [Nonempty Λ] [Profiles] {b : ℕ} {B H δ a : ℝ}
  {A₁ : Env Y₁} {A₂ : Env Y₂}
open Real
omit [DecidableEq J] [Profiles] in
theorem marked_width (ha : |D₀| ≤ a^2) (hb : ∀ j, |(b₀) j| ≤ a^2)
    (τ : E →+* ℂ) (i : Fin r₂) :
    (sz) τ i ∈ Set.Icc (exp (-(a^2))) (exp (a^2)) := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=rk) (n:=rk)).surjective i
  have he (y : ℝ) (h : |y| ≤ a^2) : exp y ∈ Set.Icc (exp (-(a^2))) (exp (a^2)) :=
    ⟨exp_le_exp.mpr (abs_le.mp h).1, exp_le_exp.mpr (abs_le.mp h).2⟩
  cases i with
  | inr i => simpa [jointSizes] using he (-D₀) (by rwa [abs_neg])
  | inl i =>
    simp only [jointSizes,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    unfold baseSizes
    rcases e i with (j|j)|j
    · exact he _ (hb j)
    · exact he 0 (by rw [abs_zero]; exact sq_nonneg a)
    · exact he 0 (by rw [abs_zero]; exact sq_nonneg a)

theorem Split.forward_marked [NeZero r₄] {u : Fin r₄}
    (F : Split E Λ A₁ A₂ b p u) (P : History G σ → Packets E Λ G r₄ b)
    (W : WindowPrice.System E) (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
    (L Q : Factor E r₂) (h : Fin r₂ → ℝ)
    (hx : Valid B H p.val x) (hf : P (x.basal p s).history = F.packets)
    (ht : Legal B H L h) (hB : 1 ≤ B) (hH : 0 ≤ H) (hb : 0 < b) (hw : 0 < F.ω) :
    let R := F.program x D₁ L Q (evenDepth r₂ H)
    Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x 0 (fun l =>
      (W.C.cost (R.xTest (F.S l) h) - W.C.cost (R.leftBase (F.S l))) / F.scale -
        mainBill h (rowRate L (sz) ((C).offset p (k l))) (physicalJet A.m q₀ N₀ e L)) := by
  have he := forward_extension A e D₀ J₀ r hr p s L h P W k x D₁ u hx ht hB hH hb
    (by rw [hf]; exact hw)
  rw [hf] at he
  simp_rw [F.lane_income x D₁ L Q (evenDepth r₂ H) h _ W s (hx.fresh p le_rfl).1] at he
  exact he

theorem Split.rear_marked [NeZero r₂] {u : Fin r₄}
    (F : Split E Λ A₁ A₂ b p u) (P : History G σ → Packets E Λ G r₄ b)
    (W : WindowPrice.System E) (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
    (L : Factor E r₂) (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x) (hf : P (x.basal p s).history = F.packets)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : exp (3*a^3) ≤ B) (hb : 0 < b) (hw : 0 < F.ω)
    (hL : IsUnit L) (hbound : ∀ (τ : E →ₐ[ℚ] ℂ) i j, ‖τ (L i j:E)‖ ≤ exp (a^2))
    (hD₀ : |D₀| ≤ a^2) (hbase : ∀ j, |(b₀) j| ≤ a^2)
    (q : Fin r₂ → ℕ) (hq : ∀ i, (q i:ℝ) ∈ Set.Icc (exp (a^3)) (exp (2*a^3))) :
    ∃ Q : Factor E r₂, Q.IsLowerTriangular ∧ (∀ i, Q i i = q i) ∧ Q.det ≠ 0 ∧
      (∀ (τ : E →ₐ[ℚ] ℂ) i j, ‖τ ((Q*L) i j:E)‖ ≤ exp (3*a^3)) ∧
      let R := F.program x D₁ L Q (evenDepth r₂ H)
      Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x 0 (fun l =>
        W.C.cost (R.reverse (F.S l) (F.T l)) / F.scale -
          (W.C.cost (R.leftBase (F.S l)) / F.scale + W.C.cost (R.yTest (F.T l) 0) / F.scale) -
          rearBill H (innerPoint r₂ H) (rowRate L (sz) ((C).offset p (k l)))
            (fun j => Module.finrank ℚ E * Real.log (q j)) -
          (r₂:ℕ)*(H*(Module.finrank ℚ E*δ))) := by
  exact F.rounded_rear x D₁ L P W (C) k s hδ ha hx hf hD hH hB hb hw hL hbound
    (sz) (marked_scale A e D₀ J₀ r hr x.history p s)
    (marked_width e D₀ hD₀ hbase) (fun _ => rfl) q hq

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.marked_width
#print axioms Erdos137.Calibration.Edge.Split.forward_marked
#print axioms Erdos137.Calibration.Edge.Split.rear_marked
