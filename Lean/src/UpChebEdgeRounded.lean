import UpChebEdgeIncome
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {p : Fin G} {t : Fin (n+n)}
local notation "wd" => (fun _ : Fin G => n+n)
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

namespace Split
open Filter Real
set_option quotPrecheck false
variable (F : Split K Λ A B b p t) (x : State K σ G (n+n)) (D : ℝ) (L : Factor K n)
    {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [Fintype Λ] [Nonempty Λ]
    (P : History G σ → Packets K Λ G (n+n) b) (W : WindowPrice.System K)
    (C : Menu K α β σ G (n+n)) (k : Λ → ℕ) (s : σ)
    {J H δ : ℝ}
local notation "d₁" => (x.basal p s).history
local notation "r₀" => evenDepth n H

omit [IsGalois ℚ K] [NeZero n] in
theorem depth_range (hx : Valid J H p.val x) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (Q : Factor K n) :
    ∃ top, ∀ a, DepthRange ((F.program x D L Q r₀).d a) top r₀ := by
  let d := (F.program x D L Q r₀).d
  have hn (i : Fin b × Rows) : 0 ≤ d i := by
    exact add_nonneg hD (sum_nonneg fun j _ => ((hx.test j).box.2 _).1)
  have hr := even_range (n:=n) hH
  refine ⟨(∑ i, d i) + r₀ 0,fun a =>
    ⟨hn a,hr.nonneg,hr.order,add_le_add_left ?_ _⟩⟩
  exact single_le_sum (fun i _ => hn i) (mem_univ a)

/-- This cutoff depends only on the field, dimension and tolerance.
In particular the number of positions and the packets may be chosen afterwards. -/
def Wide (K : Type) [Field K] [NumberField K] (n : ℕ) (δ a : ℝ) :=
  0 ≤ a ∧ ∀ (L : Factor K n) (V : (K →+* ℂ) → Fin n → ℝ),
    IsUnit L → (∀ (τ : K →ₐ[ℚ] ℂ) i j, ‖τ (L i j:K)‖ ≤ exp (a^2)) →
    (∀ τ i, V τ i ∈ Set.Icc (exp (-(a^2))) (exp (a^2))) →
    (∀ τ, V (star τ) = V τ) →
    ∀ q : Fin n → ℕ, (∀ i, (q i:ℝ) ∈ Set.Icc (exp (a^3)) (exp (2*a^3))) →
    ∃ Q : Factor K n, Q.IsLowerTriangular ∧ (∀ i, Q i i = q i) ∧ Q.det ≠ 0 ∧
      IsUnit (dual Q L) ∧ (∀ (τ : K →+* ℂ) i j, ‖τ ((Q*L) i j:K)‖ ≤ exp (3*a^3)) ∧
      ∀ τ i, Real.log (lengthRow (stdFrame (dual Q L) τ (doubled (V τ))) (dualOrder n (.inl i))) ≤
        Real.log (lengthRow (stdFrame L τ (V τ)) i) + Real.log (q i) + δ

omit [IsGalois ℚ K] [NeZero n] in
theorem wide_eventually (hδ : 0 < δ) : ∀ᶠ a : ℝ in atTop, Wide K n δ a :=
  (eventually_ge_atTop 0).and (wide_dual K n hδ)

set_option maxHeartbeats 1300000 in
theorem rounded_rear (hδ : 0 < δ) {a : ℝ} (ha : Wide K n δ a) :
      Valid J H p.val x → P d₁ = F.packets → 0 ≤ D → 0 ≤ H →
      exp (3*a^3) ≤ J → 0 < b → 0 < F.ω →
      IsUnit L → (∀ (τ : K →ₐ[ℚ] ℂ) i j, ‖τ (L i j:K)‖ ≤ exp (a^2)) →
      ∀ V : (K →+* ℂ) → Fin n → ℝ, (∀ τ, C.scale d₁ τ p = doubled (V τ)) →
      (∀ τ i, V τ i ∈ Set.Icc (exp (-(a^2))) (exp (a^2))) →
      (∀ τ, V (star τ) = V τ) →
      ∀ q : Fin n → ℕ, (∀ i, (q i:ℝ) ∈ Set.Icc (exp (a^3)) (exp (2*a^3))) →
      ∃ Q : Factor K n, Q.IsLowerTriangular ∧ (∀ i, Q i i = q i) ∧ Q.det ≠ 0 ∧
        (∀ (τ : K →ₐ[ℚ] ℂ) i j, ‖τ ((Q*L) i j:K)‖ ≤ exp (3*a^3)) ∧
        let R := F.program x D L Q r₀
        Extension (child J H) State.step (C.rates k) (pay P W) D p.val x 0 (fun l =>
          W.C.cost (R.reverse (F.S l) (F.T l)) / F.scale -
            (W.C.cost (R.leftBase (F.S l)) / F.scale + W.C.cost (R.yTest (F.T l) 0) / F.scale) -
            rearBill H (innerPoint n H) (rowRate L V (C.offset p (k l)))
              (fun j => Module.finrank ℚ K * Real.log (q j)) -
            n*(H*(Module.finrank ℚ K*δ))) := by
  obtain ⟨ha₀,ha⟩ := ha
  intro hx hf hD hH hJ hb hw hL hl V hV hs hv q hq
  obtain ⟨Q,ht,hq',hr,_,hm,hγ⟩ := ha L V hL hl hs hv q hq
  obtain ⟨top,hd⟩ := F.depth_range x D L hx hD hH Q
  have h₀ : r₀ 0 = H := by simp [evenDepth]
  have he := even_range (n:=n) hH
  have hh : innerPoint n H ∈ orderedBox n H :=
    ⟨fun _ _ hij => he.order (Nat.succ_le_succ hij),
      fun i => ⟨he.nonneg _,(he.order (Nat.zero_le _)).trans_eq h₀⟩⟩
  have h := F.rear_extension x D L Q r₀ P W C k s hx hf
    ((one_le_exp (by positivity)).trans hJ) hH h₀ hh
    (fun τ i j => (hm τ i j).trans hJ) hb hw V hV q hδ.le hγ hd
  rw [h₀] at h
  exact ⟨Q,ht,hq',hr,fun τ => hm τ.toRingHom,h⟩

end Split
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Split.wide_eventually
#print axioms Erdos137.Calibration.Edge.Split.rounded_rear
