import UpFinalOpenTree
import ScalarFrameCarryLive
import ScalarFrameCarryEnd
import ScalarFramePriorBank

namespace Erdos137.FinalOpen

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open NumberField Finset Real
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open scoped Classical BigOperators

noncomputable section
set_option autoImplicit false

lemma poolKit_count_pos {J : Type} [Fintype J] {Z : ℕ} (l : Erdos137.Up.Leaves J Z) :
    0 < Pool.count l := by
  cases l with
  | inl _ => simp [Pool.count, Erdos137.Scalar.Sink.smallLeaves]
  | inr _ => simp [Pool.count]

lemma poolKit_extent_pos {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε : ℝ} (r : Pool.Kit T v J Z n d C ε)
    (l : Erdos137.Up.Leaves J Z) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (i : Pool.Places T) :
    0 < Pool.Kit.extent l T n d a₀ b₀ i := by
  have hc : 0 < Pool.count l := poolKit_count_pos l
  cases i with
  | inl u =>
      simp only [Pool.Kit.extent, Pool.depths, Context.layers, Pool.orders, Pool.marked,
        Sum.elim_inl, Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply,
        true_and]
      have : 0 < n * (Pool.count l * a₀) := Nat.mul_pos r.hn (Nat.mul_pos hc ha₀)
      omega
  | inr u =>
      have hm : Carry.multiplicity T u.1 ≠ 0 := (Closed.present r.closed u.1).mpr u.2
      have hmpos : 0 < Carry.multiplicity T u.1 := Nat.pos_of_ne_zero hm
      simp only [Pool.Kit.extent, Pool.depths, Context.layers, Pool.orders, Pool.marked,
        Sum.elim_inr, Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply,
        reduceCtorEq, and_false, exists_false, ↓reduceIte, add_zero]
      exact Nat.mul_pos r.hn (Nat.mul_pos hmpos (Nat.mul_pos hc hb₀))

lemma poolKit_count_d_le {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε : ℝ} (r : Pool.Kit T v J Z n d C ε)
    (l : Erdos137.Up.Leaves J Z) :
    Pool.count l * d ≤ n :=
  (Nat.mul_le_mul_right d (Pool.count_le l)).trans r.hd

theorem poolKit_symbols_finite {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) :
    Finite (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) := by
  have : NeZero (Pool.Kit.low l v T a₀ b₀) := ⟨(Pool.modulus_pos v T _ _).ne'⟩
  have : NeZero (v.resPrime.val) := ⟨v.resPrime.prop.ne_zero⟩
  infer_instance

private lemma env_atom_typed {X Y : Type} (S : Cone.Sector) (f : X → Y) :
    (Env.atom S X).Typed S f :=
  fun _ _ h => congrArg f (h le_rfl)

private lemma nat_card_fin_one (F : Type) [Finite F] :
    Nat.card (Fin 1 → F) = Nat.card F :=
  Nat.card_congr (Equiv.funUnique (Fin 1) F)

/-- Equivalence splitting `Pool.Kit.Symbols (d := d) l v T n a₀ b₀` into single-digit
coordinates `Fin 1 → Local.FieldAt (r.ctx.v u.1)` indexed by `u : (r.letters l a₀ b₀ S).ι`. -/
def poolKit_coordEquiv {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε : ℝ} (r : Pool.Kit T v J Z n d C ε)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector) :
    Pool.Kit.Symbols (d := d) l v T n a₀ b₀ ≃
      ((u : (r.letters l a₀ b₀ S).ι) → (Fin 1 → Local.FieldAt (r.ctx.v u.1))) :=
  (r.letters l a₀ b₀ S).equiv.trans
    (Equiv.piCongrRight fun u => (Equiv.funUnique (Fin 1) (Local.FieldAt (r.ctx.v u.1))).symm)

lemma poolKit_coordEquiv_isIso {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε : ℝ} (r : Pool.Kit T v J Z n d C ε)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector) :
    (Env.atom S (Pool.Kit.Symbols (d := d) l v T n a₀ b₀)).IsIso
      (Env.pi fun u : (r.letters l a₀ b₀ S).ι =>
        Env.atom S (Fin 1 → Local.FieldAt (r.ctx.v u.1)))
      (poolKit_coordEquiv r l a₀ b₀ S) := by
  intro J' x y
  constructor
  · intro h i hJ
    exact congrArg (fun f => f i) (congrArg (poolKit_coordEquiv r l a₀ b₀ S) (h hJ))
  · intro h hJ
    apply (poolKit_coordEquiv r l a₀ b₀ S).injective
    funext i
    exact h i hJ

private def poolKit_xAsk {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z n d C ε₀)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) :
    Pool.Kit.Symbols (d := d) l v T n a₀ b₀ → PUnit.{1} → Shadow.Vec K n :=
  fun sym _ => r.matrix l (r.signal l a₀ b₀ sym)

def poolKit_uMod {K : Type} [Field K] [NumberField K]
    (T : Finset (FinPlace K)) (v : FinPlace K) (J : Type) [Fintype J] (Z n d a₀ b₀ : ℕ)
    (l : Erdos137.Up.Leaves J Z) : Fin n → ℕ :=
  Pool.widths v T n (Pool.count l * d) (Pool.count l * a₀) (Pool.count l * b₀)

set_option maxHeartbeats 800000 in
/-- Core `GoodOpening` constructor for `Pool.Kit` on the depth-0 stage
`Shadow.Stage.start K (Env.atom S (Pool.Kit.Symbols (d := d) l v T n a₀ b₀))`, applying
`poolKit_leaf`, `Presentation.install`, `Twin.literal_extended`, `Pool.Kit.letters`,
`Pool.Kit.letters_env`, `Pool.Kit.tilt`, `Pool.Kit.tilt_value`, `Pool.Kit.seed_actual`,
`Pool.Kit.upward_actual`, and `via_plans` with zero error (`ε = 0`). -/
theorem poolKit_goodOpening {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z n d C ε₀)
    (l : Erdos137.Up.Leaves J Z) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (S : Cone.Sector) {s H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ i : Pool.Places T, 2 * H * (Pool.Kit.extent l T n d a₀ b₀ i : ℝ) ≤ s) :
    @GoodOpening K (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) _ _
      (poolKit_symbols_finite l a₀ b₀) ⟨0⟩ (Env.atom S _)
      B₀ (@Shadow.Stage.start _ (poolKit_symbols_finite l a₀ b₀) ⟨0⟩ K _ _ (Env.atom S _))
      (Prior.outputs (Context.ask K PUnit.{1} n S (poolKit_uMod T v J Z n d a₀ b₀ l) H)
        (env_atom_typed S (poolKit_xAsk r l a₀ b₀)))
      s (Carry.charge (r.letters l a₀ b₀ S) (fun _ => H)) 0 := by
  let X := Pool.Kit.Symbols (d := d) l v T n a₀ b₀
  have : Finite X := poolKit_symbols_finite l a₀ b₀
  have : Nonempty X := ⟨0⟩
  let xAsk := poolKit_xAsk r l a₀ b₀
  let hxAsk : (Env.atom S X).Typed S xAsk := env_atom_typed S xAsk
  let uMod := poolKit_uMod T v J Z n d a₀ b₀ l
  have hext : ∀ i : Pool.Places T, 0 < Pool.Kit.extent l T n d a₀ b₀ i :=
    poolKit_extent_pos r l ha₀ hb₀
  have hs_nonneg : 0 ≤ s := by
    have h0 : 0 ≤ 2 * H * (Pool.Kit.extent l T n d a₀ b₀ (.inl (1 : Gal(K/ℚ))) : ℝ) := by positivity
    exact h0.trans (hs (.inl (1 : Gal(K/ℚ))))
  have hm : r.ctx.Moduli (Pool.Kit.extent l T n d a₀ b₀) uMod :=
    Pool.valid r.closed r.he r.hf r.label_eq (Pool.count l * a₀) (Pool.count l * b₀)
      (poolKit_count_d_le r l)
  have hu_ne : ∀ j : Fin n, uMod j ≠ 0 := fun j => (Pool.width_pos j).ne'
  refine via_plans (P := Shadow.Stage.start K (Env.atom S X))
    (T := Prior.outputs (Context.ask K PUnit.{1} n S uMod H) hxAsk) fun L => ?_
  let P := Shadow.Stage.start K (Env.atom S X)
  let R := Shadow.Stage.start K P.env
  let I := (r.letters l a₀ b₀ S).ι
  let F_coord : I → Type := fun idx => Local.FieldAt (r.ctx.v idx.1)
  let X_coord : I → Type := fun idx => Fin 1 → F_coord idx
  let A_coord : ∀ idx, Cone.Env (X_coord idx) := fun idx => Env.atom S (X_coord idx)
  let e : X ≃ ((idx : I) → X_coord idx) := poolKit_coordEquiv r l a₀ b₀ S
  have he : P.env.IsIso (Env.pi A_coord) e := poolKit_coordEquiv_isIso r l a₀ b₀ S
  let p_coord : ∀ idx, Presentation (Shadow.Stage.start K (A_coord idx)) L s
      (⊥ : Read L.series (fun _ => A_coord idx)) :=
    fun idx => (poolKit_leaf r l a₀ b₀ S L s H hH idx).pres
  have hp_coord : ∀ idx, (p_coord idx).Over id :=
    fun idx => (poolKit_leaf r l a₀ b₀ S L s H hH idx).isOver
  have ht_coord : ∀ idx, RingTree L (F_coord idx) (⊥ : Read L.series (fun _ => A_coord idx))
      id S H (Shadow.Stage.start K (A_coord idx)).base 0 :=
    fun idx => (poolKit_leaf r l a₀ b₀ S L s H hH idx).tree
  have hr : Reusable (P.join R) L s := by
    have hPR : Portable (P.join R) s := (Portable.start K (Env.atom S X) s).join (Portable.start K P.env s)
    exact ⟨hPR.raised L, hPR.copy L⟩
  obtain ⟨Q, t, m, G, send, hQbase, hQerr, hGlow, hsend, hseen, hpure⟩ :=
    Presentation.install p_coord hp_coord ht_coord he hr
  let u : ℝ := s / 2
  have hu_pos : 0 ≤ u := by positivity
  have hshift : 2 * u ≤ s := by dsimp [u]; linarith
  let g₀ : Pool.Places T → Gradient := fun i =>
    { base := s
      depth := 0
      step := u / (Pool.Kit.extent l T n d a₀ b₀ i : ℝ)
      bonus := H
      slack := 0
      span := u
      pos := hH
      pos' := by
        have hnpos : (0 : ℝ) < Pool.Kit.extent l T n d a₀ b₀ i := by exact_mod_cast hext i
        rw [le_div_iff₀ hnpos]
        have hsi := hs i
        dsimp only [u]
        linarith
      slack_pos := le_rfl }
  let c : I → Column t.q.work.Y := fun idx =>
    { R := Local.Ext (r.ctx.divides idx.1) (r.ctx.simple idx.1) n
      F := Local.FieldAt (r.ctx.v idx.1)
      comm := inferInstance
      domain := Local.domain (r.ctx.divides idx.1) (r.ctx.simple idx.1) r.hn
      field := inferInstance
      s := (r.site idx.1).s
      g := g₀ idx.1
      C := S
      n := Pool.Kit.extent l T n d a₀ b₀ idx.1
      pos := hext idx.1
      h := H
      t := s + H + u
      hot := by dsimp [g₀]; linarith
      spare := by simp [g₀]
      width := by
        have hne : (Pool.Kit.extent l T n d a₀ b₀ idx.1 : ℝ) ≠ 0 := by
          exact_mod_cast (hext idx.1).ne'
        simp [g₀, div_mul_cancel₀ _ hne]
      raw := fun z => ((r.site idx.1).extraction (Pool.Kit.extent l T n d a₀ b₀ idx.1))
        (r.matrix l (r.signal l a₀ b₀ (t.q.work.proj z)))
      clean := fun z => (r.digits l a₀ b₀) (t.q.work.proj z) idx.1 }
  let a : Cone.Rows X := r.letters l a₀ b₀ S
  have ha : a.env = Env.atom S X := r.letters_env l a₀ b₀ S
  let D : Carry.Tilt a := r.tilt l a₀ b₀ S
  have hQbase0 : Q.base = 0 := by simp [hQbase, Shadow.Stage.start]
  have hQerr0 : Q.err = 0 := by simp [hQerr, Shadow.Stage.start]
  have hRerr0 : R.err = 0 := rfl
  have hPerr0 : P.err = 0 := rfl
  have hcharge_eq : G.low - Q.base = Carry.charge a (fun _ => H) := by
    rw [hGlow]
    simp only [Prior.mass, nat_card_fin_one, sub_zero]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rfl
  have hClean : t.Pure c G.observations := by
    refine hpure c (fun _ => rfl) fun idx y y' hy => ?_
    funext ⟨k0, hk0⟩
    have hk0' : k0 = 0 := Nat.lt_one_iff.mp hk0
    subst hk0'
    rw [hsend y idx, hsend y' idx]
    change (r.digits l a₀ b₀) (t.q.work.proj y) idx.1 idx.2 =
      (r.digits l a₀ b₀) (t.q.work.proj y') idx.1 idx.2
    exact congrFun hy idx.2
  have hLiteral : t.Literal c (extendRead R (Test.read L (Prior.outputs (Context.ask K PUnit.{1} n S uMod H) hxAsk))) := by
    have hLit := Twin.literal_extended (P := P) (R := R) t r.ctx r.hn
      (Pool.Kit.extent l T n d a₀ b₀) hxAsk c hm hu_ne (fun _ => rfl) (fun _ => PUnit.unit)
      (fun idx z z' hred => congrFun hred idx.1)
    have hEq : P.aux + (Prior.outputs (Context.ask K PUnit.{1} n S uMod H) hxAsk : WindowPrice.Test K P.env) =
        Prior.outputs (Context.ask K PUnit.{1} n S uMod H) hxAsk := by
      change (0 : WindowPrice.Test K P.env) + _ = _
      exact zero_add _
    exact hEq ▸ hLit
  have hproj_typed_zero : ∀ {W : World L.series} {z : W.Val (fun _ => t.q.work.Y)},
      W.Assigns (fun _ => ((P.join R).join t.q.work).env) z →
      W.Typed S (fun j w => t.q.work.proj (z j w)) ∧
      W.At 0 (fun j w => t.q.work.proj (z j w)) := by
    intro W z ha_y
    have hloc : ((P.join R).join t.q.work).env.Local (Env.atom S X) t.q.work.proj :=
      ((P.join R).join t.q.work).loc
    have htyp : W.Typed S (fun j w => t.q.work.proj (z j w)) :=
      ha_y.typed (.of_forall fun _ _ _ h => hloc h le_rfl)
    have h0 : W.At 0 (fun j w => t.q.work.proj (z j w)) :=
      ha_y.zero.of_factors (.of_forall fun _ _ _ h => congrArg t.q.work.proj h)
    exact ⟨htyp, h0⟩
  have hPaired : ∀ idx : I, (c idx).Paired (m.solid.r.shared ha D.slope) := by
    intro idx W z hz
    have hz' := (Raised.seen m.solid.r ha D.slope).mp hz
    have ⟨htW, h0W⟩ := hproj_typed_zero
      (@World.Sees.assigns _ _ _ W (fun _ => ((P.join R).join t.q.work).Y)
        (fun _ => ((P.join R).join t.q.work).env) z
        (fun _ => t.q.work.fin) (fun _ => t.q.work.ne) m.solid.r.U hz'.1)
    have hi_at : ∀ (i : Pool.Places T) (j : Fin (Pool.Kit.extent l T n d a₀ b₀ i)),
        W.At (Cone.up ((g₀ i).base - (g₀ i).step * 2 ^ 0 * ↑(j : ℕ)))
          (fun t' w' => (r.digits l a₀ b₀) (t.q.work.proj (z t' w')) i j) := by
      intro i j
      have hspan : (g₀ i).step * 2 ^ 0 * ↑(Pool.Kit.extent l T n d a₀ b₀ i) = (g₀ i).span := by
        have hne : (Pool.Kit.extent l T n d a₀ b₀ i : ℝ) ≠ 0 := by
          exact_mod_cast (hext i).ne'
        dsimp [g₀]
        rw [pow_zero, mul_one, div_mul_cancel₀ _ hne]
      have htv := r.tilt_value l a₀ b₀ S i j (g₀ i) 0 hspan
      have hsub := hz'.2 ⟨i, j⟩
      change W.At (Cone.up (s + (g₀ idx.1).span * D.slope ⟨i, j⟩))
        (fun t' w' => (r.digits l a₀ b₀) (t.q.work.proj (z t' w')) i j) at hsub
      have hsp_eq : (g₀ idx.1).span = (g₀ i).span := rfl
      rw [hsp_eq, htv] at hsub
      simpa only [g₀, sub_eq_add_neg, neg_mul] using hsub
    have htr := r.seed_actual l (W := W) (a := a₀) (b := b₀) (k := 0)
      (N := Pool.Kit.extent l T n d a₀ b₀ idx.1)
      (B := S) (t := s + H + u) g₀ (fun j w => t.q.work.proj (z j w))
      htW h0W (hext idx.1) (fun _ => le_rfl) hext
      (fun i => by
        have hne : (Pool.Kit.extent l T n d a₀ b₀ i : ℝ) ≠ 0 := by exact_mod_cast (hext i).ne'
        dsimp [g₀]
        rw [pow_zero, mul_one, div_mul_cancel₀ _ hne])
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i j => by
        have hnpos : (0 : ℝ) < Pool.Kit.extent l T n d a₀ b₀ j := by exact_mod_cast hext j
        dsimp [g₀]
        rw [le_div_iff₀ hnpos]
        have hsi := hs j
        dsimp only [u]
        linarith)
      hi_at idx.1
    exact ⟨_, inferInstance, _, _, htr⟩
  have hFar : ∀ (W : World L.series) (z : W.Val fun _ => t.q.work.Y),
      m.solid.r.Pins (D.high s H u) W z → ∀ idx : I, (c idx).Far H z := by
    intro W z hz idx
    have ⟨htW, h0W⟩ := hproj_typed_zero
      (@World.Sees.assigns _ _ _ W (fun _ => ((P.join R).join t.q.work).Y)
        (fun _ => ((P.join R).join t.q.work).env) z
        (fun _ => t.q.work.fin) (fun _ => t.q.work.ne) m.solid.r.U hz.1)
    let g_far : Pool.Places T → Gradient := fun i => (g₀ i).far H
    have hspan_far : ∀ i : Pool.Places T,
        (g_far i).step * 2 ^ 0 * ↑(Pool.Kit.extent l T n d a₀ b₀ i) = (g_far i).span := by
      intro i
      have hne : (Pool.Kit.extent l T n d a₀ b₀ i : ℝ) ≠ 0 := by exact_mod_cast (hext i).ne'
      dsimp [g_far, Gradient.far, g₀]
      rw [pow_zero, mul_one, mul_assoc, div_mul_cancel₀ _ hne]
    have hi_far : ∀ (i : Pool.Places T) (j : Fin (Pool.Kit.extent l T n d a₀ b₀ i)),
        W.At (Cone.up ((g_far i).base - (g_far i).step * 2 ^ 0 * ↑(j : ℕ)))
          (fun t' w' => (r.digits l a₀ b₀) (t.q.work.proj (z t' w')) i j) := by
      intro i j
      have hsub := hz.2 ⟨i, j⟩
      have htv := r.tilt_value l a₀ b₀ S i j (g_far i) 0 (hspan_far i)
      change W.At (Cone.up (s + H + 2 * u * D.slope ⟨i, j⟩))
        (fun t' w' => (r.digits l a₀ b₀) (t.q.work.proj (z t' w')) i j) at hsub
      have hsp_eq : 2 * u = (g_far i).span := by simp [g_far, Gradient.far, g₀]
      rw [hsp_eq, htv] at hsub
      simpa only [g_far, Gradient.far, g₀, sub_eq_add_neg, add_assoc, neg_mul] using hsub
    have htr := r.seed_actual l (W := W) (a := a₀) (b := b₀) (k := 0)
      (N := Pool.Kit.extent l T n d a₀ b₀ idx.1)
      (B := S) (t := s + H + u) g_far (fun j w => t.q.work.proj (z j w))
      htW h0W (hext idx.1) (fun _ => le_rfl) hext hspan_far
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i j => by
        have hnpos : (0 : ℝ) < Pool.Kit.extent l T n d a₀ b₀ j := by exact_mod_cast hext j
        dsimp [g_far, Gradient.far, g₀]
        rw [← mul_div_assoc, le_div_iff₀ hnpos]
        have hsi := hs j
        dsimp only [u]
        linarith)
      hi_far idx.1
    exact ⟨_, _, _, _, htr.ready, htr.raw⟩
  have hBack : ∀ (W : World L.series) (z : W.Val fun _ => t.q.work.Y),
      m.solid.r.Pins (D.back s H u) W z → ∀ idx : I, (c idx).Back H z := by
    intro W z hz idx
    have : IsDomain (Local.Ext (r.ctx.divides idx.1) (r.ctx.simple idx.1) n) := (c idx).domain
    have ⟨htW, h0W⟩ := hproj_typed_zero
      (@World.Sees.assigns _ _ _ W (fun _ => ((P.join R).join t.q.work).Y)
        (fun _ => ((P.join R).join t.q.work).env) z
        (fun _ => t.q.work.fin) (fun _ => t.q.work.ne) m.solid.r.U hz.1)
    let g_back : Gradient := (g₀ idx.1).back H
    have hspan_back : g_back.step * 2 ^ 0 * ↑(Pool.Kit.extent l T n d a₀ b₀ idx.1) = g_back.span := by
      have hne : (Pool.Kit.extent l T n d a₀ b₀ idx.1 : ℝ) ≠ 0 := by
        exact_mod_cast (hext idx.1).ne'
      dsimp [g_back, Gradient.back, g₀]
      rw [pow_zero, mul_one, div_mul_cancel₀ _ hne]
    have hspan_orig : (g₀ idx.1).step * 2 ^ 0 * ↑(Pool.Kit.extent l T n d a₀ b₀ idx.1) = (g₀ idx.1).span := by
      have hne : (Pool.Kit.extent l T n d a₀ b₀ idx.1 : ℝ) ≠ 0 := by
        exact_mod_cast (hext idx.1).ne'
      dsimp [g₀]
      rw [pow_zero, mul_one, div_mul_cancel₀ _ hne]
    have hi_back : ∀ j : Fin (Pool.Kit.extent l T n d a₀ b₀ idx.1),
        W.At (Cone.up (g_back.base - g_back.span + g_back.step * 2 ^ 0 * ↑(j : ℕ)))
          (fun t' w' => (r.digits l a₀ b₀) (t.q.work.proj (z t' w')) idx.1 j) := by
      intro j
      have hsub := hz.2 ⟨idx.1, j⟩
      have htv := r.tilt_value l a₀ b₀ S idx.1 j (g₀ idx.1) 0 hspan_orig
      change W.At (Cone.up (s + H - u * D.slope ⟨idx.1, j⟩))
        (fun t' w' => (r.digits l a₀ b₀) (t.q.work.proj (z t' w')) idx.1 j) at hsub
      have h_eq : s + H - u * D.slope ⟨idx.1, j⟩ =
          g_back.base - g_back.span + g_back.step * 2 ^ 0 * ↑(j : ℕ) := by
        have hsp : (g₀ idx.1).span = u := rfl
        have htv' : u * D.slope ⟨idx.1, j⟩ = -((g₀ idx.1).step * 2 ^ 0 * ↑(j : ℕ)) := by
          simpa [hsp] using htv
        rw [htv']
        simp [g_back, Gradient.back, g₀]
      rw [← h_eq]
      exact hsub
    have hrising := r.upward_actual l (W := W) (a := a₀) (b := b₀) (k := 0)
      (N := Pool.Kit.extent l T n d a₀ b₀ idx.1)
      (B := S) g_back idx.1 (fun j w => t.q.work.proj (z j w))
      htW h0W le_rfl hspan_back hi_back
    refine ⟨_, inferInstance, _, _, hrising, ?_⟩
    have heq : (fun j w =>
        ((leaf (Pool.Kit.extent l T n d a₀ b₀ idx.1)).fieldEval ((r.site idx.1).s.base (hext idx.1))
          (Pool.Kit.extent l T n d a₀ b₀ idx.1))
          ((r.site idx.1).s.series (Pool.Kit.extent l T n d a₀ b₀ idx.1)
            (Pool.Kit.extent l T n d a₀ b₀ idx.1) (r.value l a₀ b₀ idx.1 (t.q.work.proj (z j w))))) =
        fun j w => (c idx).clean (z j w) := by
      funext j w
      rw [Uniform.series_field]
      exact (r.digits_eval l a₀ b₀ (t.q.work.proj (z j w)) idx.1).symm
    rw [heq]
    refine Linked.refl ?_ ?_
    · exact htW.map fun _ => (fun sym => (r.digits l a₀ b₀) sym idx.1)
    · exact h0W.of_factors (.of_forall fun _ _ _ h => congrArg (fun sym => (r.digits l a₀ b₀) sym idx.1) h)
  let plan : m.Plan ha D c (extendRead R (Test.read L (Prior.outputs (Context.ask K PUnit.{1} n S uMod H) hxAsk))) G u H :=
    { positive := hH
      width := hu_pos
      shift := hshift
      base := fun _ => rfl
      common := fun _ => rfl
      visible := fun _ => le_rfl
      headroom := fun _ => by simp [c, g₀]
      literal := hLiteral
      clean := hClean
      paired := hPaired
      far := hFar
      back := hBack }
  refine ⟨R, ((idx : I) → X_coord idx), inferInstance, inferInstance, Env.pi A_coord, Q, e, t, m, I, inferInstance,
    c, a, ha, D, G, u, H, 0, 0, ⟨plan⟩, ?_, ?_, ?_⟩
  · linarith [hcharge_eq]
  · linarith
  · simp [Shadow.Stage.start, hRerr0, hQerr0]

/-- Single-leaf (`d = 0, T = {l}`) zero-error `Shadow.Fleet` directly realizing `Pool.Kit`
at leaf `l` without `Factory.run`. -/
def poolKit_singleLeaf_fleet {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z n d C ε₀)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector) :
    @Shadow.Fleet K (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) (Erdos137.Up.Leaves J Z) _ _ n
      (poolKit_symbols_finite l a₀ b₀) ⟨0⟩ PUnit.{1} (Env.atom S _)
      (fun _ j sym => if j = l then r.matrix l (r.signal l a₀ b₀ sym) else 0)
      0 (fun _ => 0) (fun _ => 1) (fun _ _ => S) 0 {l} S Finset.univ :=
  let X := Pool.Kit.Symbols (d := d) l v T n a₀ b₀
  letI : Finite X := poolKit_symbols_finite l a₀ b₀
  letI : Nonempty X := ⟨0⟩
  { work := @Shadow.Stage.start X (poolKit_symbols_finite l a₀ b₀) ⟨0⟩ K _ _ (Env.atom S X)
    flat := ⟨PUnit.{1}, inferInstance, inferInstance, (Equiv.prodPUnit X).symm, fun _ => rfl⟩
    out := fun _ sym => r.matrix l (r.signal l a₀ b₀ sym)
    typed := fun _ => env_atom_typed S _
    ok := fun _ _ z _ _ _ _ i => by
      simpa [Shadow.Stage.start, id] using
        (Branch.leaf (K := K) (P := Erdos137.Up.Leaves J Z) (e := 0) (weight := fun _ => 1)
          (I := fun _ _ => S)
          (x := fun j r' t' w' => (if j = l then r.matrix l (r.signal l a₀ b₀ (id (z t' w'))) else 0) r')
          (h := 0) (d := 0) l i (by norm_num)) }

/-- Initial depth-0 page `Prior.page (poolKit_singleLeaf_fleet r l a₀ b₀ S) 0 0`. -/
def poolKit_startPage {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z n d C ε₀)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector) :
    Prior.Page K PUnit.{1} n S :=
  haveI : Finite (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) := poolKit_symbols_finite l a₀ b₀
  haveI : Nonempty (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) := ⟨0⟩
  Prior.page (poolKit_singleLeaf_fleet r l a₀ b₀ S) 0 0

/-- Applying `initial_opening` (`ScalarFrameCarryLive.lean:191`) to `poolKit_singleLeaf_fleet`
and `poolKit_goodOpening`. -/
theorem poolKit_initial_opening {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z n d C ε₀)
    (l : Erdos137.Up.Leaves J Z) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (S : Cone.Sector) {s H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ i : Pool.Places T, 2 * H * (Pool.Kit.extent l T n d a₀ b₀ i : ℝ) ≤ s) :
    let uQ := Context.ask K PUnit.{1} n S (poolKit_uMod T v J Z n d a₀ b₀ l) H
    let p₀ := poolKit_startPage r l a₀ b₀ S
    @Opening K p₀.Ω _ _ _ _ p₀.env B₀
      (p₀.marker + Prior.outputs uQ p₀.typed)
      (p₀.base +
        S.mass * H * (↑(Module.finrank ℚ K) *
          (↑n * (Erdos137.Up.portion l *
            Pool.amount v T n (Pool.denom J Z * d) (Pool.denom J Z * a₀) (Pool.denom J Z * b₀))))) := by
  have : Finite (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) := poolKit_symbols_finite l a₀ b₀
  have : Nonempty (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) := ⟨0⟩
  let y := poolKit_singleLeaf_fleet r l a₀ b₀ S
  let uQ := Context.ask K PUnit.{1} n S (poolKit_uMod T v J Z n d a₀ b₀ l) H
  have hGood := poolKit_goodOpening B₀ r l ha₀ hb₀ S hH hs
  have hAuxEq : y.work.aux + Prior.outputs uQ (Prior.vector_typed y) =
      Prior.outputs uQ (env_atom_typed S (poolKit_xAsk r l a₀ b₀)) := by
    change 0 + Prior.outputs uQ (Prior.vector_typed y) = _
    rw [zero_add]
    rfl
  have hGood' : GoodOpening B₀ y.work (y.work.aux + Prior.outputs uQ (Prior.vector_typed y)) s
      (Carry.charge (r.letters l a₀ b₀ S) (fun _ => H)) 0 := by
    rw [hAuxEq]
    exact hGood
  have hCharge := r.letters_charge l a₀ b₀ S H
  have hOpen := initial_opening y uQ hGood'
  rw [hCharge, sub_zero] at hOpen
  exact hOpen

/-- Applying `initial_net` (`ScalarFrameCarryLive.lean:200`) to `poolKit_singleLeaf_fleet`
and `poolKit_goodOpening`, expressed via `r.ctx.logSize`. -/
theorem poolKit_initial_net {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z n d C ε₀)
    (l : Erdos137.Up.Leaves J Z) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (S : Cone.Sector) {s H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ i : Pool.Places T, 2 * H * (Pool.Kit.extent l T n d a₀ b₀ i : ℝ) ≤ s) :
    let uQ := Context.ask K PUnit.{1} n S (poolKit_uMod T v J Z n d a₀ b₀ l) H
    let p₀ := poolKit_startPage r l a₀ b₀ S
    S.mass * H * r.ctx.logSize (Pool.Kit.extent l T n d a₀ b₀) ≤ p₀.net B₀ uQ := by
  have : Finite (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) := poolKit_symbols_finite l a₀ b₀
  have : Nonempty (Pool.Kit.Symbols (d := d) l v T n a₀ b₀) := ⟨0⟩
  let y := poolKit_singleLeaf_fleet r l a₀ b₀ S
  let uQ := Context.ask K PUnit.{1} n S (poolKit_uMod T v J Z n d a₀ b₀ l) H
  have hGood := poolKit_goodOpening B₀ r l ha₀ hb₀ S hH hs
  have hAuxEq : y.work.aux + Prior.outputs uQ (Prior.vector_typed y) =
      Prior.outputs uQ (env_atom_typed S (poolKit_xAsk r l a₀ b₀)) := by
    change 0 + Prior.outputs uQ (Prior.vector_typed y) = _
    rw [zero_add]
    rfl
  have hGood' : GoodOpening B₀ y.work (y.work.aux + Prior.outputs uQ (Prior.vector_typed y)) s
      (Carry.charge (r.letters l a₀ b₀ S) (fun _ => H)) 0 := by
    rw [hAuxEq]
    exact hGood
  have hNet := initial_net y uQ hGood'
  have hValid := (r.valid_signal l a₀ b₀).2
  have hCharge := r.letters_charge l a₀ b₀ S H
  rw [sub_zero, hCharge, ← hValid] at hNet
  exact hNet

/-! ### Deterministic `Env.pi` Product Opening & Net Lower Bounds (No `Factory.run`) -/

/-- Canonical local projection from an `Env.pi` product environment to its `i`-th factor. -/
theorem localPi {ι : Type} [Finite ι] {X : ι → Type} (A : ∀ i, Cone.Env (X i)) (i : ι) :
    (Env.pi A).Local (A i) (fun x => x i) :=
  fun _ _ _ h => h i

/-- Pullback sum of tests on an `Env.pi` product environment. -/
def testPi {K ι : Type} [Field K] [Fintype ι] {X : ι → Type} {A : ∀ i, Cone.Env (X i)}
    (t : ∀ i, WindowPrice.Test K (A i)) : WindowPrice.Test K (Env.pi A) :=
  ∑ i, (t i).pull (localPi A i)

/-- Cold cost decomposition of an `Env.pi` product test via `B₀.C_transfer.cost_pi`. -/
theorem cost_testPi {K ι : Type} [Field K] [NumberField K] [Profiles]
    (B₀ : WindowPrice.System K) [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    [∀ i, Nonempty (X i)] {A : ∀ i, Cone.Env (X i)} (t : ∀ i, WindowPrice.Test K (A i)) :
    B₀.C.cost (testPi t) = ∑ i, B₀.C.cost (t i) :=
  B₀.C_transfer.cost_pi t

/-- Cold price lower bound for a deterministic `Env.pi` product test from per-coordinate
`Carry.Opening` certificates, without invoking `Factory.run`. -/
theorem opening_cost_pi {K ι : Type} [Field K] [NumberField K]
    [Profiles] [Bose] [Degree.SegreTheory]
    (B₀ : WindowPrice.System K) [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    [∀ i, Nonempty (X i)] {A : ∀ i, Cone.Env (X i)}
    (t : ∀ i, WindowPrice.Test K (A i)) (a : ι → ℝ)
    (h : ∀ i, Opening B₀ (t i) (a i)) :
    ∑ i, a i ≤ B₀.C.cost (testPi t) := by
  rw [cost_testPi]
  exact Finset.sum_le_sum fun i _ => (h i).price

/-- Coordinatewise `Env.pi` product page combining independent coordinate pages `p i`
over `Env.pi (fun i => (p i).env)`. -/
def pagePi {K ι Q₀ : Type} [Field K] [NumberField K] [Fintype ι]
    {n : ℕ} {J : Cone.Sector} (p : ι → Page K Q₀ n J) :
    Page K (ι × Q₀) n J where
  Ω := ∀ i : ι, (p i).Ω
  fin := inferInstance
  ne := inferInstance
  env := Env.pi fun i => (p i).env
  value := fun ω iq => (p iq.1).value (ω iq.1) iq.2
  typed := fun _ _ h => funext fun iq => congrFun ((p iq.1).typed (h iq.1)) iq.2
  marker := testPi fun i => (p i).marker
  base := ∑ i, (p i).base

/-- Sum of per-coordinate `GoodOpening` / `initial_net` bounds for a deterministic `Env.pi`
product page, directly compatible with `LowerStart` on `Env.pi` packets. -/
theorem net_pi_of_cost {K ι Q₀ R₀ : Type} [Field K] [NumberField K] [Profiles]
    [Fintype ι] [Fintype R₀] {n : ℕ} {J : Cone.Sector}
    (B₀ : WindowPrice.System K) (p : ι → Page K Q₀ n J)
    (r : ι → R₀ → Query K (Q₀ → Shadow.Vec K n) J)
    (t : ∀ i : ι, WindowPrice.Test K (p i).env)
    (ht : ∀ i, t i = (p i).marker + Prior.outputs (r i) (p i).typed)
    (a : ι → ℝ)
    (ha : ∀ i, a i ≤ (p i).net B₀ (r i)) :
    ∑ i, a i ≤ B₀.C.cost (testPi t) - (pagePi p).base := by
  have h1 : ∑ i, a i ≤ ∑ i, (B₀.C.cost (t i) - (p i).base) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ht i]
    exact ha i
  rw [Finset.sum_sub_distrib, ← cost_testPi B₀ t] at h1
  exact h1

/-- Direct `Env.pi` product cost lower bound from per-coordinate `GoodOpening` certificates
without requiring `Factory.run`. -/
theorem net_pi_of_goodOpening {K ι : Type} [Field K] [NumberField K]
    [Profiles] [Bose] [Degree.SegreTheory]
    (B₀ : WindowPrice.System K) [Fintype ι]
    {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {A : ∀ i, Cone.Env (Y i)} (P : ∀ i, Shadow.Stage K (A i))
    (t : ∀ i, WindowPrice.Test K (P i).env) {s : ℝ} (M ε : ι → ℝ)
    (h : ∀ i, GoodOpening B₀ (P i) (t i) s (M i) (ε i)) :
    ∑ i, ((P i).base + M i - ε i) ≤ B₀.C.cost (testPi t) :=
  opening_cost_pi B₀ t _ fun i => (h i).opening

end

end Erdos137.FinalOpen

#print axioms Erdos137.FinalOpen.poolKit_goodOpening
#print axioms Erdos137.FinalOpen.poolKit_singleLeaf_fleet
#print axioms Erdos137.FinalOpen.poolKit_initial_opening
#print axioms Erdos137.FinalOpen.poolKit_initial_net
#print axioms Erdos137.FinalOpen.cost_testPi
#print axioms Erdos137.FinalOpen.opening_cost_pi
#print axioms Erdos137.FinalOpen.net_pi_of_cost
#print axioms Erdos137.FinalOpen.net_pi_of_goodOpening
