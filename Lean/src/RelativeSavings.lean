/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/JetBounds/Savings.lean, Apache License 2.0.
The scalar Design only reads w,c,d from f. The two actual linear forms
and the arithmetic coefficients are separate arguments.
-/
import RelativeRows
import RelativeEnvelope
import OAI.NumberTheory.Beal.JetBounds.Savings

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {b : Budget p}
  {Q : Prism p E} (T : Frame L Q b) (I : Sector)
  {a d : Q.R} {m : ℕ} {s : Finset (E →+* ℂ_[p])}
  {hot cold : s → 𝓞 E} {δ A U H B : ℝ} {D : Band} {f : Spectral.Flag}

theorem stable (d : Q.R) (m j : ℕ) (g : Strip b) :
    (block T I d m j g).Stable :=
  T.C.stable_star (T.stable_block I m j g) _

theorem one_le_two (hs : Q.xi m = a*d) (g : Strip b) :
    block T I d m 1 g ≤ block T I d m 2 g := by
  rw [← cancel T I hs]
  exact T.C.star_le (stable T I d m 2 g) _

theorem mono (d : Q.R) (m j : ℕ) : Monotone (block T I d m j) :=
  fun _ _ h => T.C.star_mono _ (T.block_mono I _ _ h)

theorem ceil (d : Q.R) (m j : ℕ) {g : Strip b} {t : ℝ} (h : g.Ceil t) :
    (block T I d m j g).Ceil t :=
  (T.ceil_F I g h).of_le (le_block T I d m j g)

theorem tilt (d : Q.R) (m j : ℕ) (g : Strip b) {t : ℝ} {x : Q.R} (h : Q.AtLeast x t) :
    T.C.star x (block T I d m j g) ≤ block T I d m j (g.tilt t) := by
  by_cases hx : x = 0
  · rw [hx,Coeff.star_zero]; exact bot_le
  let i : Slot p E := (m,Classical.ofNonempty)
  rw [block,Coeff.star_swap,T.block_teich I _ _ i h.1 hx]
  apply T.C.star_mono
  apply T.block_mono
  refine Strip.le_of_pos fun r hr => ?_
  simp only [Strip.tilt, Strip.lower]
  gcongr
  exact h.2 hx _

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
  (α β : ∀ i, Y i →+ T.X i)

def requests (m : ℕ) (s : Finset (E →+* ℂ_[p])) (hot cold : s → 𝓞 E)
    (D : Band) (U : ℝ) : BProbe L I Y :=
  Finset.univ.sup fun σ : s =>
    (T.jet I (m,σ.val) 2 (Strip.rect b D U)).pull
      (T.C.row α β (Q.of (hot σ)) (Q.of (cold σ)))

variable (c : Cleared Q m a δ f.c f.d s hot cold)

def common := T.C.row α β c.z (c.t₀ + a*c.t₁)

private theorem envelope_entry (m : ℕ) (z : Q.R) (σ : s) (g : Strip b) :
    T.C.star z (T.jet I (m,σ.val) 2 g) ≤ envelope T I s m z g := by
  unfold envelope Frame.joint
  apply T.C.star_mono
  have h := Finset.le_sup (f:=fun τ : s => T.jet I (m,τ.val) 2 g) (Finset.mem_univ σ)
  exact h

theorem request_le (hm : m ≤ b.shifts) (R : Design b D m f A U c.Z H B) :
    requests T I α β m s hot cold D U ≤
      (envelope T I s m c.pivot R.g).pull (common T α β c) := by
  apply Finset.sup_le
  intro σ _
  let i : Slot p E := (m,σ.val)
  have ene : c.z ^ 2 ≠ 0 := by
    intro he
    have h := congrArg (Q.ev i) he
    rw [map_pow,map_zero] at h
    exact pow_ne_zero _ (Q.teich_ne c.teich c.ne _) h
  have ht : T.jet I i 2 (Strip.rect b D U) ≤ T.C.star (c.z^2) (T.jet I i 2 R.g) := by
    rw [T.jet_teich I _ _ (Q.teich_pow c.teich _) ene,Prism.w_pow,c.w,Nat.cast_ofNat,
      ← mul_div_assoc]
    exact T.jet_mono I _ _ R.target
  refine (pull_mono _ ht).trans (le_trans ?_
    (pull_mono _ (envelope_entry T I m c.pivot σ R.g)))
  rw [common,Coeff.row_star,Coeff.row_star]
  exact T.C.row_mod α β _ (T.kill_jet I (s:=i) hm le_rfl _) (c.alpha σ) (c.beta σ)

def Covers (G : BProbe L I Y) (t : ℝ) : Prop :=
  ∀ W : BProbe L I T.X, W.Ceil t → W.pull α ≤ G

variable {α β} {G : BProbe L I Y} (R : Design b D m f A U c.Z H B)

def extra (d : Q.R) (β : ∀ i, Y i →+ T.X i) : BProbe L I Y :=
  (block T I d m 1 R.extra).pull β

def shorter (d : Q.R) : BProbe L I T.X :=
  block T I d m 1 R.h₁ ⊔ block T I d m 2 R.h₂

theorem shorter_pull (hs : Q.xi m = a*d) (hm : m ≤ b.shifts)
    (ha : Covers T I α G (A+f.w/2)) (hb : Covers T I β G (A-f.w/2)) :
    (shorter T I c R d).pull (common T α β c) ≤ extra T I c R d β ⊔ G := by
  unfold shorter common extra
  refine (T.C.row_le α β _ _ _).trans (sup_le ?_ ?_)
  · apply le_sup_of_le_right
    have hz : T.C.star c.z (block T I d m 2 R.h₁) ≤
        block T I d m 2 (R.h₁.tilt (c.Z / factor p m)) :=
      tilt T I d m 2 R.h₁ ⟨c.teich,fun _ i => (c.w i).ge⟩
    apply ha
    refine ((ceil T I d m 2 R.alpha).of_le hz).of_le (T.C.star_mono _ ?_)
    exact sup_le (one_le_two T I hs _) (mono T I d m 2 R.order)
  refine (pull_mono _ (T.C.star_add c.t₀ (a*c.t₁) _)).trans ?_
  rw [pull_sup,Coeff.star_mul,Coeff.star_sup _ a,kill T I hs hm,bot_sup_eq,cancel T I hs]
  refine sup_le ?_ (le_sup_of_le_left (pull_mono _
    ((tilt T I d m 1 _ c.deriv).trans (mono T I d m 1 R.deriv))))
  rw [Coeff.star_sup,pull_sup]
  refine sup_le_sup ?_ ?_
  · exact pull_mono _ ((tilt T I d m 1 _ c.value).trans (mono T I d m 1 R.beta₁))
  · exact hb _ ((ceil T I d m 2 R.beta₂).of_le (tilt T I d m 2 _ c.value))

theorem savings (hs : Q.xi m = a*d)
    (hpr : Associated (∏ σ ∈ s, Q.eta (m,σ)) a) (hm : m ≤ b.shifts)
    (ha : Covers T I α G (A+f.w/2)) (hb : Covers T I β G (A-f.w/2))
    (h : block T I d m 2 (R.g.tilt B) ≤ envelope T I s m c.pivot R.g) :
    (requests T I α β m s hot cold D U).defect G ≤
      ((envelope T I s m c.pivot R.g).cap - s.card * (R.h₁.area + R.h₂.area))
       + s.card * (R.extra.area - R.free.area) := by
  refine (defect_triangle _ (extra T I c R d β ⊔ G) _).trans (add_le_add ?_ ?_)
  · refine (defect_mono (request_le T I α β c hm R)
      (shorter_pull T I c R hs hm ha hb)).trans ((defect_pull_le ..).trans ?_)
    rw [shorter,defect_of_ge,mixed_cap T I hs hm hpr R.order]
    refine (sup_le ?_ ?_).trans h
    · exact (one_le_two T I hs _).trans (mono T I d m 2 R.shorter)
    · exact mono T I d m 2 (R.order.trans R.shorter)
  · have free := hb _ (ceil T I d m 1 R.cold)
    rw [defect,sup_right_idem,← defect]
    refine (defect_mono le_rfl free).trans ((defect_pull_le ..).trans ?_)
    rw [defect_of_ge (mono T I d m 1 R.free_le),first_cap T I hs hm hpr,
      first_cap T I hs hm hpr,mul_sub]

end Erdos364.Relative
