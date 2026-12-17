import GeomBook

/- The archimedean balance for the same routing batch as the live
   readings. First combine the exact radial correction with all
   marker fees, then average over the representative embeddings. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Joint Real Filter NumberField
open scoped Classical BigOperators Topology
variable {D E X : Type} [Field E] [NumberField E] [Fintype D] [DecidableEq D]
  {A : Env X} (P : Mux E A Unit D 1) {g : Factor} {n : ℕ}

structure Ledger (E D : Type) [Field E] [NumberField E] (n : ℕ) where
  low : InfinitePlace E → WindowProtocol D n → D → ℝ
  high : InfinitePlace E → WindowProtocol D n → D → ℝ
  energy : InfinitePlace E → WindowProtocol D n → ℝ

namespace Ledger
variable (H : Ledger E D n)

def radii (g : Factor) (C : ℝ) (v : InfinitePlace E) : Routing.Radii (P.grid g n) :=
  Clock.radius P g (H.low v) (H.high v) C

def norm (g : Factor) (b : D → ℝ) (v : InfinitePlace E) :=
  (∑ s, H.energy v s) + (∑ f : Clock.Path D n, Clock.tip P g n f * Clock.q P f.1 / 2) +
    ∑ f : Clock.Path D n, Clock.tip P g n f * b f.1

def site (g : Factor) (v : InfinitePlace E) (s : WindowProtocol D n) :=
  H.energy v s + ∑ i, Clock.rowFee P g (H.low v) (H.high v) s i

def tail (κ : ℝ) (b : D → ℝ) (i : D) :=
  κ * (b i + (1-eulerMascheroniConstant)*Clock.q P i/2)

def cutoff (n : ℕ) (κ C : ℝ) :=
  κ * (Fintype.card (Clock.Path D n) : ℝ) * (exp (-2*C)/2)

theorem balance (C κ : ℝ) (b : D → ℝ) (v : InfinitePlace E) :
    κ * H.norm P g b v + κ * markerFee (P.grid g n) C +
      Routing.radialCost (P.grid g n) κ (H.radii P g C v) =
    (∑ s, κ * H.site P g v s) + (∑ f : Clock.Path D n, Clock.tip P g n f * tail P κ b f.1) +
      cutoff (D := D) n κ C := by
  rw [Clock.radial P g]
  unfold norm site radii cutoff
  rw [← mul_sum,sum_add_distrib]
  have ht : (∑ f : Clock.Path D n, Clock.tip P g n f * tail P κ b f.1) =
      κ * (∑ f : Clock.Path D n, Clock.tip P g n f * b f.1) +
      κ * (∑ f : Clock.Path D n,
        (1-eulerMascheroniConstant) * (Clock.tip P g n f * Clock.q P f.1) / 2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold tail; ring
  rw [ht]
  linear_combination κ * Clock.book P g (H.low v) (H.high v) C

variable [Finite X] {κ : ℝ} (G : Plan E A) (Y : Joint.Rows E A) (hk : 0 < κ)

def Covered (g : Factor) := ∀ s : WindowProtocol D n,
    (𝔼 σ : E →+* ℂ, κ * H.site P g (InfinitePlace.mk σ) s) ≤
      (P.factor g s).val * (κ*G.rest.fee + κ*(Y.test hk).fee + Y.archDebt) +
      𝔼 σ : E →+* ℂ, κ * G.sheet hk (P.factor g s) (InfinitePlace.mk σ)

theorem estimate (h : H.Covered P G Y hk g) (C : ℝ) (b : D → ℝ) :
    (𝔼 σ : E →+* ℂ, κ * H.norm P g b (InfinitePlace.mk σ)) +
      κ * markerFee (P.grid g n) C +
      (𝔼 σ : E →+* ℂ, Routing.radialCost (P.grid g n) κ (H.radii P g C (InfinitePlace.mk σ))) ≤
    sheets P G Y hk (tail P κ b) g n + cutoff (D := D) n κ C := by
  have he := expect_congr (s := univ) rfl (fun σ _ => H.balance P (g := g) C κ b (InfinitePlace.mk σ))
  simp only [expect_add_distrib,Fintype.expect_const] at he
  rw [he, sheets,expect_sum_comm,expect_sum_comm,← sum_add_distrib]
  exact add_le_add (add_le_add (sum_le_sum fun s _ => h s) le_rfl) le_rfl

variable (W : Joint.Common E) {C u T ε : ℝ}
  {R : Routing (P.grid g n)}

theorem height (h : H.Covered P G Y hk g) (V : Finset (FinPlace E)) (b : D → ℝ)
    (Q : R.Batch κ T C u (H.radii P g C))
    (he : cutoff (D := D) n κ C +
      (Newton.mass V + 1)*u*markerFee (P.grid g n) C ≤ ε/4)
    (hq : ∃ᶠ k in W.Z.U, ∃ h : Q.n ≤ W.Z.b k,
      letI : Fintype ((P.grid g n).Assign (W.Z.b k)) := Fintype.ofFinite _
      ∀ v, κ * ((Q.d _ h).info v).B ≤ κ * H.norm P g b v + ε/4) :
    Q.Height W V (sheets P G Y hk (tail P κ b) g n) ε := by
  apply hq.mono
  rintro k ⟨ht,hb⟩
  refine ⟨ht,?_⟩
  let : Fintype ((P.grid g n).Assign (W.Z.b k)) := Fintype.ofFinite _
  have hh : (𝔼 σ : E →+* ℂ, κ * ((Q.d _ ht).info (InfinitePlace.mk σ)).B) ≤
      (𝔼 σ : E →+* ℂ, κ * H.norm P g b (InfinitePlace.mk σ)) + ε/4 := by
    simpa only [expect_add_distrib,Fintype.expect_const] using
      (expect_le_expect (s := univ) fun (σ : E →+* ℂ) _ => hb (InfinitePlace.mk σ))
  linarith only [hh,he,H.estimate P G Y hk h C b]

end Ledger
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Ledger.balance
#print axioms Erdos137.Relative.Multiplex.Ledger.height
