import GeomMuxSheet

/- Final normalization. Only the deformed unmarked prices above the
   OAI baseline and the Hermite energy bound are needed. Both refer
   to the same family of deformations and the same index. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter NumberField
open scoped Classical BigOperators
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) (P : Mux E A J D N)

def deformed {κ T C u : ℝ} {b : ℕ} (d : Sites U P κ T C u b) :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  𝔼 σ : E →+* ℂ, (d (InfinitePlace.mk σ)).price (up (Mux.height 1 T))

theorem shifted (κ T C u : ℝ) (b : ℕ) (hu : 0 < u) (hb : 0 < b)
    (d : Sites U P κ T C u b) :
    (pack U P κ T C u b hu hb d).probe.shifted = deformed U P d - rawCold U P T b := by
  unfold Joint.Probe.shifted
  rw [expect_sub_distrib,Fintype.expect_const]
  rfl

def Local (V : Finset (FinPlace E)) (κ B ε : ℝ) : Prop :=
  ∃ᶠ T in atTop, ∃ C u : ℝ, ∃ hu : 0 < u, ∃ᶠ k in U.Z.U,
    ∃ d : Sites U P κ T C u (U.Z.b k),
      let c := (pack U P κ T C u (U.Z.b k) hu (U.Z.b_pos k) d).probe.correction
      deformed U P d - rawBase U P T k ≤
        P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) + c + ε/2 ∧
      averageB U P d +
        (κ + (mass V + 1)*u) * markerFee P C + c ≤ B + ε/2/2

theorem arch {V : Finset (FinPlace E)} {κ B ε : ℝ} (he : 0 < ε)
    (h : Local U P V κ B ε) : Arch U P V κ B ε := by
  unfold Local at h
  unfold Arch
  refine (h.and_eventually (ice U P (half_pos he))).mono ?_
  rintro T ⟨⟨C,u,hu,hT⟩,hi⟩
  refine ⟨C,u,hu,?_⟩
  have hr := (vanishes U P κ).eventually (gt_mem_nhds (half_pos (half_pos he)))
  refine (hT.and_eventually (hi.and hr)).mono ?_
  rintro k ⟨⟨d,hd,hb⟩,hk,hs⟩
  refine ⟨d,?_⟩

  constructor
  · rw [shifted]
    linarith only [hd,hk]
  · rw [norms]
    linarith only [hb,hs]

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.arch
