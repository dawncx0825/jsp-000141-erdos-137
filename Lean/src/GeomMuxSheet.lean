import GeomMuxGrid
import GeomMuxDrop
import GeomMuxZoom
import GeomTariffTarget

/- A sheet for the very index selected by Gauss transfer. No change
   of ambient system, ensemble, marker scheme or edge frequencies
   between the finite and infinite estimates is permitted. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) (P : Mux E A J D N)

abbrev Sites (κ T C u : ℝ) (b : ℕ) :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  ∀ v : InfinitePlace E, PlaceData U.S
    (chain (merge P (algebraMap E (AlgebraicClosure E)) 1 T true b))
    (slope P 1 T 0 b) C u (κ/b) (κ/u) b v

def pack (κ T C u : ℝ) (b : ℕ) (hu : 0 < u) (hb : 0 < b)
    (d : Sites U P κ T C u b) : U.Sheet κ where
  X := P.Assign b
  fx := Fintype.ofFinite _
  I := D
  ι _ := Fin (N+1)
  R := chain (merge P (algebraMap E (AlgebraicClosure E)) 1 T true b)
  H := up (Mux.height 1 T)
  site _ := rfl
  b := b
  pos := hb
  C := C
  ε := u
  eps := hu
  w := slope P 1 T 0 b
  d := d
  sector := P.sector
  freq i j := (bandAt (P.base i) j.val).lo
  positive _ _ := Band.pos _

theorem loss_eq (κ T C u : ℝ) (b : ℕ) (hu : 0 < u) (hb : 0 < b)
    (d : Sites U P κ T C u b) (v : FinPlace E) :
    (pack U P κ T C u b hu hb d).probe.localLoss v = loss P U.S v κ T b := rfl

theorem penalty_eq (κ T C u : ℝ) (b : ℕ) (hu : 0 < u) (hb : 0 < b)
    (d : Sites U P κ T C u b) (V : Finset (FinPlace E)) :
    (pack U P κ T C u b hu hb d).probe.penalty V =
      (mass V + 1 + κ/u) * markerDrop P U.S T C u b := rfl

theorem penalty (V : Finset (FinPlace E)) {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ T in atTop, ∀ C u : ℝ, 0 < u → ∀ η : ℝ, 0 < η → ∀ᶠ k in U.Z.U,
      (mass V + 1 + κ/u) * markerDrop P U.S T C u (U.Z.b k) ≤
        (κ + (mass V + 1)*u) * markerFee P C + η := by
  have := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have hs : U.S.Valid := Newton.valid_on_core U.core
  filter_upwards [marker_bound P U.Z hs U.P.v₀] with T hT
  intro C u hu η hη
  have hm : 0 ≤ mass V := sum_nonneg fun v _ => v.place.weight_pos.le
  have hp : 0 < mass V + 1 + κ/u := by positivity
  have h := hT C u hu
  rw [← mk_const,mk_le] at h
  filter_upwards [h _ (div_pos hη hp)] with k hk'
  refine (mul_le_mul_of_nonneg_left hk' hp.le).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ hp.ne',← mul_assoc,add_mul,div_mul_cancel₀ _ hu.ne',
    add_comm ((mass V + 1)*u)]

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.pack
#print axioms Erdos137.Relative.Multiplex.penalty

end

/- Normalized local inputs. Subtract the same cold baseline as in
   the finite transfer. The overhead vanishes along the chosen zoom
   even though the assignment alphabet varies with its parameter. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Finset Filter Asymptotic NumberField Real Topology
open scoped Classical BigOperators
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) (P : Mux E A J D N)

def rawBase (T : ℝ) (k : U.Z.I) :=
  P.baseCost 1 T (U.Z.b k) (fun I => ((U.Z.coldLab U.P.v₀).lab k).μ I (U.Z.b k))

def rawCold (T : ℝ) (b : ℕ) :=
  (chain (merge P (algebraMap E (AlgebraicClosure E)) 1 T true b)).cold U.S (slope P 1 T 0 b)

theorem ice {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ k in U.Z.U,
      P.cost (U.Z.coldLab U.P.v₀) 0 ≤ rawCold U P T (U.Z.b k) - rawBase U P T k + ε := by
  have := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have hs : U.S.Valid := Newton.valid_on_core U.core
  filter_upwards [merged_both (F := AlgebraicClosure E) P U.P.v₀ 0 one_pos 0
    (half_pos he)] with T hc
  have h : Near (cold P U.Z T - base P U.Z U.P.v₀ T)
      (P.cost (U.Z.coldLab U.P.v₀) 0) (ε/2) := by
    rw [cold_eq P U.Z hs U.P.v₀]
    have hi := hc true (U.Z.coldLab U.P.v₀) (fun k => U.Z.b k)
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩ (algebraMap E (AlgebraicClosure E)) U.S.arena
      rfl (fun k => U.S.generic_lab (U.Z.cold U.P.v₀ k))
    simp [Mux.correction] at hi
    exact hi
  have h' : const U.Z.U (P.cost (U.Z.coldLab U.P.v₀) 0 - ε/2) ≤
      mk U.Z.U (fun k => rawCold U P T (U.Z.b k)) - mk U.Z.U (rawBase U P T) := h.lower
  rw [← Asymptotic.mk_const,← Asymptotic.mk_sub,Asymptotic.mk_le] at h'
  filter_upwards [h' _ (half_pos he)] with k hk
  linarith only [hk]

def remainder (κ : ℝ) (b : ℕ) :=
  κ/b * ((Fintype.card D : ℝ) + (1+2*(Fintype.card D : ℝ))*log (Nat.card (P.Assign b)))

theorem vanishes (κ : ℝ) : Tendsto (fun k => remainder P κ (U.Z.b k)) U.Z.U (𝓝 0) := by
  have hb : Tendsto (fun k => (U.Z.b k : ℝ)) U.Z.U atTop :=
    tendsto_natCast_atTop_atTop.comp U.Z.tendsto_b
  have hf : Tendsto (fun k => κ*(Fintype.card D:ℝ)/(U.Z.b k:ℝ)) U.Z.U (𝓝 0) :=
    tendsto_const_nhds.div_atTop hb
  have hg := (P.tends_log_card.comp hb).const_mul (κ*(1+2*(Fintype.card D:ℝ)))
  rw [mul_zero] at hg
  have hh := hf.add hg
  rw [zero_add] at hh
  apply hh.congr
  intro k
  simp only [Function.comp_apply,remainder]
  ring

def averageB {κ T C u : ℝ} {b : ℕ} (d : Sites U P κ T C u b) :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  𝔼 σ : E →+* ℂ, κ * (d (InfinitePlace.mk σ)).B

theorem norms (κ T C u : ℝ) (b : ℕ) (hu : 0 < u) (hb : 0 < b)
    (d : Sites U P κ T C u b) :
    (pack U P κ T C u b hu hb d).probe.norms =
      averageB U P d + remainder P κ b := by
  let : Fintype (P.Assign b) := Fintype.ofFinite _
  unfold averageB
  have h : (0:ℝ) < b := Nat.cast_pos.mpr hb
  rw [← Fintype.expect_const (ι := E →+* ℂ) (remainder P κ b),← expect_add_distrib]
  apply expect_congr rfl
  intro σ _
  change κ / b * (b * (d (InfinitePlace.mk σ)).B + overhead D (P.Assign b) +
    (chain (merge P (algebraMap E (AlgebraicClosure E)) 1 T true b)).trial.dim) = _
  rw [Wired.trial_dim,overhead,remainder]
  field_simp
  ring

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.ice
#print axioms Erdos137.Relative.Multiplex.vanishes
#print axioms Erdos137.Relative.Multiplex.norms

end

/- The remaining archimedean problem is local to a given multiplex.
   The ordinary finite losses and the loss of removing the common
   marker envelope have been discharged for every such multiplex. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter NumberField
open scoped Classical BigOperators
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E)

/-- The two estimates concern the same places and the same trial.
    The discounts are the original multiplex discounts, computed
    before removing the finite grids. -/
def Arch (P : Mux E A J D N) (V : Finset (FinPlace E)) (κ B ε : ℝ) : Prop :=
  ∃ᶠ T in atTop, ∃ C u : ℝ, ∃ hu : 0 < u, ∃ᶠ k in U.Z.U,
    ∃ d : Sites U P κ T C u (U.Z.b k),
      let s := (pack U P κ T C u (U.Z.b k) hu (U.Z.b_pos k) d).probe
      s.shifted ≤ P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) -
        P.cost (U.Z.coldLab U.P.v₀) 0 + s.correction + ε ∧
      s.norms + (κ + (mass V + 1)*u) * markerFee P C + s.correction ≤ B + ε/2

variable (P : Mux E A Unit D 1) [DecidableEq D] {t : Test E A} {κ : ℝ}
  {Y : Joint.Rows E A} {hk : 0 < κ}

theorem estimate (V : Finset (FinPlace E)) (g : Factor) (n : ℕ)
    (hp : t.Pure) (hm : Exact P (t + Y.test hk)) (F : ℝ) {ε : ℝ} (he : 0 < ε)
    (h : Arch U (P.grid g n) V κ
      ((∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (F + Y.archDebt)) ε) :
    Nonempty (U.Estimate (t + Y.test hk) Y V hk (fun s : Mux.WindowProtocol D n => P.factor g s)
      F ε) := by
  unfold Arch at h
  obtain ⟨T,⟨C,u,hu,ht⟩,hl,hd⟩ := (h.and_eventually
    ((thermal_grid U P g n V hk hp Y hm he).and (penalty U (P.grid g n) V hk))).exists
  obtain ⟨k,⟨d,hs,hc⟩,hv,hb⟩ := (ht.and_eventually
    (hl.and (hd C u hu _ (half_pos he)))).exists
  let s := pack U (P.grid g n) κ T C u (U.Z.b k) hu (U.Z.b_pos k) d
  refine ⟨s,hv,hs.trans (add_le_add (add_le_add (discount_grid U P hm.toMatch g n hk)
    le_rfl) le_rfl),?_⟩
  have hx := penalty_eq U (P.grid g n) κ T C u (U.Z.b k) hu (U.Z.b_pos k) d V
  change s.probe.penalty V = _ at hx
  rw [hx]
  change s.probe.norms + _ + s.probe.correction ≤ _ at hc
  linarith only [hc,hb]

theorem target [IsTotallyComplex E] (f : ℕ → ℝ → ℝ) (G : Plan E A)
    (hp : G.rest.Pure) (hm : Exact P (G.test + Y.test hk))
    (h : ∀ V : Finset (FinPlace E), (G.test + Y.test hk).Covered V →
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ g : Factor, ∀ ε : ℝ, 0 < ε →
        Arch U (P.grid g n) V κ
          ((∑ s : Mux.WindowProtocol D n, (P.factor g s).val) *
            (G.budget κ f + κ * (Y.test hk).fee + δ + Y.archDebt)) ε) :
    Target U.P f G Y hk := by
  apply U.target
  intro V hV δ hδ
  obtain ⟨n,hn⟩ := h V hV δ hδ
  refine ⟨Mux.WindowProtocol D n,inferInstance,inferInstance,P.ratioProd,?_⟩
  intro g ε hε
  exact estimate U P V g n (Joint.Rows.pure_group G hp) hm _ hε (hn g ε hε)

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.estimate
#print axioms Erdos137.Relative.Multiplex.target
