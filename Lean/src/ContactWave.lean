import ContactShared

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

def bandLevel (t : ℝ) : ℕ :=
  (if t ∈ Set.Ioc (3/25:ℝ) 1 then 1 else 0) +
    (if t ∈ Set.Ioc (3/10:ℝ) 1 then 1 else 0)

theorem bandLevel_eq (t : ℝ) : (bandLevel t : ℝ) = Mixed.profile t := by
  simp only [bandLevel,Mixed.profile,Mixed.layer,Set.indicator]
  split_ifs <;> norm_num

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} {S : Selected v D z f}
  {χ : ℂ_[v.resPrime]} {w : ℝ} (B : ∀ i, Wave S χ w i) (t : ℝ) (m : ℕ)

def activePast : Past D.Q ((emb v 1).comp (algebraMap F E)) m where
  U i := D.A.map (B i.val).B.U
  V i := subRow (B i.val).B D.A
  k j := bandLevel (t / (v.resPrime.val:ℝ)^j)
  live i τ := by
    rw [D.A.ev,mem_fiber.mp τ.property]
    exact norm_pos_iff.mp ((B i.val).B.normU.symm ▸ exp_pos _)

theorem activePast_eq :
    (∑ σ, (activePast B t m).cost σ) / (v.resPrime.val:ℝ)^m =
      older D.Q ((emb v 1).comp (algebraMap F E)) m t :=
  (activePast B t m).normal t (fun _ _ => bandLevel_eq _)

theorem activePast_accepts (a b : D.Q.R) :
    (activePast B t m).accepts a b ↔ ∀ i : Fin m,
      ∀ τ : Branch E ((emb v 1).comp (algebraMap F E)),
      D.Q.eta (i.val,τ.val)^bandLevel (t / (v.resPrime.val:ℝ)^i.val) ∣
        (B i.val).B.liftedRow D.A a b := Iff.rfl

def bandCharge (S : Selected v D z f) (n m : ℕ) (t w : ℝ) :=
  let p := (v.resPrime.val:ℝ)
  let d := (finrank F E:ℝ)
  let δ := deltaLocal F E v.resPrime
  let s := t/p^m
  let x := w * p^m
  (mixedRate (fun _ => firstRate n d δ (S.u m) x)
    (fun _ => bothRate n d δ (S.u m) (S.b m) x) s)/p^m -
    index n * (Mixed.profile s * older D.Q ((emb v 1).comp (algebraMap F E)) m t)/2

variable [LinearOrder (Branch E ((emb v 1).comp (algebraMap F E)))]
  (X : ∀ σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
  (Y : ∀ σ, FullTurn (B m).B D.A (activePast B t m) σ 1)

def bandMinors (n : ℕ) :=
  let p := (v.resPrime.val:ℝ)
  let a := ∑ σ, (X σ).value n
  let b := ∑ σ, (Y σ).value n
  mixedRate (fun _ => a) (fun _ => a+b) (t/p^m) / p^m

variable [FiniteDimensional F E] [IsGalois ℚ E] {r : 𝓞 F}
  (hr : r^2 = 3) (hF : finrank ℚ F = 2)

include hr hF in
theorem band_lower (n : ℕ) : bandCharge S n m t w ≤ bandMinors B t m X Y n := by
  obtain ⟨h1,h2⟩ := full_lower X Y n D.along hr hF (B m).real D.comparable
  have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  let s := t/(v.resPrime.val:ℝ)^m
  have hu (h : s ∈ Set.Ioc (3/25:ℝ) (3/10)) :
      s ∈ Set.Ioc (3/25:ℝ) 1 ∧ s ∉ Set.Ioc (3/10:ℝ) 1 :=
    ⟨⟨h.1,le_trans h.2 (by norm_num)⟩,fun a => h.2.not_gt a.1⟩
  have hv (h : s ∈ Set.Ioc (3/10:ℝ) 1) : s ∈ Set.Ioc (3/25:ℝ) 1 :=
    ⟨lt_trans (by norm_num) h.1,h.2⟩
  have hw (h : s ∈ Set.Ioc (3/25:ℝ) 1) (hn : s ∉ Set.Ioc (3/10:ℝ) 1) :
      s ∈ Set.Ioc (3/25:ℝ) (3/10) := ⟨h.1,le_of_not_gt (fun q => hn ⟨q,h.2⟩)⟩
  unfold bandCharge bandMinors
  dsimp only
  rw [← activePast_eq B]
  simp only [mixedRate,Mixed.profile,Mixed.layer,Set.indicator]
  by_cases hl : s ∈ Set.Ioc (3/25:ℝ) (3/10)
  · rw [if_pos hl,if_neg (hu hl).2,if_pos (hu hl).1,if_pos hl,if_neg (hu hl).2,if_neg (hu hl).2]
    field_simp
    linarith only [h1]
  by_cases hh : s ∈ Set.Ioc (3/10:ℝ) 1
  · rw [if_neg hl,if_pos hh,if_pos (hv hh),if_neg hl,if_pos hh,if_pos hh]
    field_simp
    linarith only [h2]
  have hn : s ∉ Set.Ioc (3/25:ℝ) 1 := fun h => hl (hw h hh)
  rw [if_neg hl,if_neg hh,if_neg hn,if_neg hh,if_neg hl,if_neg hh]
  simp

end
end Erdos137.Relative
#print axioms Erdos137.Relative.band_lower
