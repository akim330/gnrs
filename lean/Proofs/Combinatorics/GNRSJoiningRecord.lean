import Proofs.Combinatorics.GNRSJoiningRecordRoutes
import Proofs.Combinatorics.GNRSJoiningRecordBars
import Proofs.Combinatorics.GNRSPartingInside

/-!
# The pattern recorded by the second strip

The chosen bars of the second strip are lifted to the parent's cell. Their
ends are continued along the parent's columns to row e. If the second
strip is compatible with the two rings, add the chords carried by the
first strip. The result is a thick crosscap or a thick handle, realized
by routes on the gates of row e.

The child lies in the common society and misses the bars and their
columns. So its columns and all lifts of its subsets miss the routes.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V]

/-- A column of the parent which continues an active column. It is kept,
and it meets the common society only in the core of its ring. -/
theorem Inside.column {G E F : SimpleGraph V} {N M : List V} {S T Y Z K : Set V}
    {n₀ d₀ n d s e ρ : ℕ} {A : Active G S Y N n₀ d₀} {a : Active E T Z M n d}
    {g : Fin n → Fin n₀} {D₀ : Rotation A.P} {D : Rotation a.P}
    {l₀ : Halo (internal G S) Y A.K (nodes A.L) D₀ (A.U.wheel e).rim}
    (w : Inside A a g s e F K l₀) (hr : 1 ≤ ρ) (rd : ρ < d)
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel ρ).rim} (o : Oriented a.U ρ l)
    (j : Fin n) : A.U.privatePath (s+ρ) e (g j) ⊆ K ∧
      A.U.privatePath (s+ρ) e (g j) ∩ T ⊆ l.core := by
  refine ⟨(private_mono A.U (by omega) _).trans (w.columns j),fun x m => ?_⟩
  by_contra out
  exact Set.disjoint_left.mp (w.tail ρ hr rd D l o j) m.1 ⟨m.2,out⟩

/-- (R) The recorded pattern: middle bars, parent's columns, and arms. -/
theorem Twin.record {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V}
    {i : Fin q} {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
    {D : Column.Rotation a.P} {c e : ℕ}
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {W K : Set V} {ℓ N M κ : ℕ} (tw : Twin a A h g W K ℓ N M) (le : κ ≤ ℓ)
    (_cuts : a.Cuts D) (og : Oriented a.U e g) (ed : e ≤ d)
    (live : ∀ ⦃x y⦄, (pressed E T W K).Adj x y → x ∉ Z ∪ W)
    {D₀ : Column.Rotation (tw.act 0).P} {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ}
    {b : tw.Cut 0 D₀ r c₁ q₁} {b' : tw.Cut 1 D₁ r c₁ q₁} (σ : b.Second b' k w₀)
    (tr : Shrink (pressed E T W K) K (tw.T₂ ∩ σ.dead) (Paired.held K σ))
    -- the bars used
    (I : Fin κ → Fin σ.w) (mono : StrictMono I) (lo : ∀ t, σ.l < (I t).val)
    (hi : ∀ t, (I t).val < σ.l+k+1)
    -- the child: its vertex set C and its columns
    {C : Set V} (hC : C ⊆ tw.T₂ ∩ Paired.held K σ) {z : ℕ} (col : Fin z → Fin (tw.cols 0))
    (inc : StrictMono col)
    (side : (∀ j t, col j < σ.f (I t)) ∨ ∀ j t, σ.f (I t) < col j)
    (bars : ∀ t, Disjoint (σ.bar (I t).val) C)
    (first : ∀ t, Disjoint (a.U.privatePath (tw.base 0+(r+c₁)) e (tw.col 0 (σ.f (I t)))) C)
    (last : ∀ t, Disjoint (a.U.privatePath (tw.base 1+(r+c₁)) e (tw.col 1 (σ.g (I t)))) C) :
    ∃ (F : Family n) (B : Chord n → Set V) (v : Fin n), Matching F ∧
      (Crosscap F κ ∨ Handle F κ) ∧ StrictMono (clock v ∘ (tw.col 0 ∘ col)) ∧
      (∀ j x, Marked F x → clock v (tw.col 0 (col j)) < clock v x) ∧
      Ear.Routes (internal E T) (a.region g) (a.U.stop (e-1)) F B ∧
      Aside a (tw.trim.twice tr) C (tw.col 0 ∘ col) (tw.base 0+(r+c₁)) e F B := by
  let X (t : Fin κ) : Fin n := tw.col 0 (σ.f (I t))
  let Y (t : Fin κ) : Fin n := tw.col 1 (σ.g (I t))
  let pk (t : Fin κ) : Fin tw.k := tw.pick (Fin.castLE le t)
  let u (t : Fin κ) : Fin n := tw.band.x (pk t)
  let w (t : Fin κ) : Fin n := tw.band.y (pk t)
  have pinc : StrictMono pk := fun i j ij => tw.inc (show Fin.castLE le i < _ from ij)
  -- The cyclic order of all ends.
  have xu (i j) : clock tw.v (X i) < clock tw.v (u j) := tw.lead _ _
  have uy (i j) : clock tw.v (u i) < clock tw.v (Y j) := tw.mid _ _
  have yw (i j) : clock tw.v (Y i) < clock tw.v (w j) := tw.back _ _
  have hX : StrictMono (clock tw.v ∘ X) := fun i j ij => tw.mono 0 (σ.inc (mono ij))
  have hY : Flat.Channel.Sorted tw.v Y σ.rev := by
    have s := σ.sorted
    unfold Flat.Channel.Sorted
    split_ifs at s ⊢
    · exact fun i j ij => tw.mono 1 (s (mono ij))
    exact fun i j ij => tw.mono 1 (s (mono ij))
  have hu : StrictMono (clock tw.v ∘ u) := fun i j ij => tw.band.first (pinc ij)
  have hw : StrictAnti (clock tw.v ∘ w) := fun i j ij => tw.down (pinc ij)
  obtain ⟨hm,pattern⟩ := recorded_pattern hX hY hu hw xu uy yw
  obtain ⟨v,vm,before⟩ := recorded_cut (rev := σ.rev) (c := tw.col 0 ∘ col) (X := X)
    (fun i j ij => tw.mono 0 (inc ij))
    (side.imp (fun s j t => tw.mono 0 (s j t)) fun s j t => tw.mono 0 (s j t))
    (a := u) (fun j t => tw.lead _ _) uy yw
  have off {x y : Fin n} (h : clock tw.v x < clock tw.v y) : x ≠ y :=
    fun eq => h.ne (congrArg _ eq)
  let o₀ : Fin tw.k := ⟨0,tw.pos⟩
  -- A column of the first ring is never a column of the second one.
  have rings (i j) : tw.col 0 i ≠ tw.col 1 j := off ((tw.lead i o₀).trans (tw.mid j o₀))
  have injc (j) : Injective (tw.col j) := injective_of_clock (tw.mono j).injective
  have injY : Injective Y := by
    have s : Injective σ.g := by
      have s := σ.sorted
      split_ifs at s
      · exact s.injective
      exact s.injective
    exact (injc 1).comp (s.comp mono.injective)
  have injX : Injective X := injective_of_clock hX.injective
  have J := tw.joint live
  have r₁ := b.pos
  have r₂ := b.space
  have r₃ := b.depth
  have r₄ := b'.depth
  have room := (tw.place 0).room
  have room' := (tw.place 1).room
  have he : 1 ≤ e := by omega
  let P₀ (i : Fin (tw.cols 0)) := a.U.privatePath (tw.base 0+(r+c₁)) e (tw.col 0 i)
  let P₁ (i : Fin (tw.cols 1)) := a.U.privatePath (tw.base 1+(r+c₁)) e (tw.col 1 i)
  have cp (i) : P₀ i ⊆ K ∧ P₀ i ∩ tw.T₂ ⊆ b.active.core :=
    (tw.place 0).column (by omega) (by omega) b.mid i
  have cp' (i) : P₁ i ⊆ K ∧ P₁ i ∩ tw.T₂ ⊆ b'.active.core :=
    (tw.place 1).column (by omega) (by omega) b'.mid i
  have keep₀ (i) : P₀ i ⊆ Paired.held K σ :=
    Paired.held_core σ (cp i).1 ((cp i).2.trans Set.subset_union_left)
  have keep₁ (i) : P₁ i ⊆ Paired.held K σ :=
    Paired.held_core σ (cp' i).1 ((cp' i).2.trans Set.subset_union_right)
  -- The pins are the first vertices of the columns used.
  have pin₀ (t) : σ.pin true (I t).val ∈ P₀ (σ.f (I t)) := by
    rw [Paired.pin_first σ (I t).isLt,(tw.place 0).stop _ (by omega),
      ← Nat.add_sub_assoc (by omega : 1 ≤ r+c₁)]
    exact private_first a.U (by omega) (by omega) ed _
  have pin₁ (t) : σ.pin false (I t).val ∈ P₁ (σ.g (I t)) := by
    rw [Paired.pin_second σ (I t).isLt,(tw.place 1).stop _ (by omega),
      ← Nat.add_sub_assoc (by omega : 1 ≤ r+c₁)]
    exact private_first a.U (by omega) (by omega) ed _
  have soc (t) : σ.bar (I t).val ⊆ tw.T₂ := Paired.bar_society σ (lo t) (hi t)
  have held (t) : σ.bar (I t).val ⊆ Paired.held K σ :=
    Paired.bar_held σ J.sub (lo t) (hi t)
  have miss₀ (t) {i} (ne : σ.f (I t) ≠ i) : Disjoint (σ.bar (I t).val) (P₀ i) := by
    apply Set.disjoint_left.mpr
    intro x hx p
    have eq := Paired.bar_first σ tw.dis (lo t) (hi t) hx ((cp i).2 ⟨p,soc t hx⟩)
    exact Set.disjoint_left.mp (private_apart a.U he ed ((injc 0).ne ne)) (eq ▸ pin₀ t) p
  have miss₁ (t) {i} (ne : σ.g (I t) ≠ i) : Disjoint (σ.bar (I t).val) (P₁ i) := by
    apply Set.disjoint_left.mpr
    intro x hx p
    have eq := Paired.bar_second σ tw.dis (lo t) (hi t) hx ((cp' i).2 ⟨p,soc t hx⟩)
    exact Set.disjoint_left.mp (private_apart a.U he ed ((injc 1).ne ne)) (eq ▸ pin₁ t) p
  let p := tw.trim.twice tr
  -- A lifted bar stays strictly inside row e.
  have deep (t) : Disjoint (p.lift (σ.bar (I t).val)) g.core := by
    apply Set.disjoint_left.mpr
    intro x hx core
    refine (tw.place 0).under ?_ core
    rcases p.extra _ (held t) hx with m | m
    · exact .inl (soc t m)
    by_cases k : x ∈ K
    · exact .inl (by_contra fun out => m.1.2 ⟨k,fun q => out q.1⟩)
    exact .inr ⟨m.1.1,k⟩
  have ne (i j) : X i ≠ Y j := rings _ _
  obtain ⟨B₁,form,routes⟩ := a.prolong og ed (X := X) (Y := Y)
    (s₀ := tw.base 0+(r+c₁)) (s₁ := tw.base 1+(r+c₁)) (by omega) (by omega) injX injY ne
    (L := fun t => p.lift (σ.bar (I t).val))
    (fun t => p.conn _ (held t) (Paired.bar_conn σ J tr (lo t) (hi t))) deep
    (fun t t' h => p.apart _ (held t) _ (held t') (σ.ladder.distinct (lo t) (hi t) (lo t') (hi t')
      fun eq => h (mono.injective (Fin.ext eq))))
    (fun t => ⟨_,p.keep _ (held t) (σ.ladder.thread _ (lo t) (hi t)).left,pin₀ t⟩)
    (fun t => ⟨_,p.keep _ (held t) (σ.ladder.thread _ (lo t) (hi t)).right,pin₁ t⟩)
    (fun t t' h => p.miss (held t) (keep₀ _)
      (miss₀ t fun eq => h (injX (congrArg (tw.col 0) eq))))
    (fun t t' h => p.miss (held t) (keep₁ _)
      (miss₁ t fun eq => h (injY (congrArg (tw.col 1) eq))))
  obtain ⟨s,split⟩ := tw.trim.twice_lift tr
  -- The first lift only adds vertices of the common society.
  have mid {L : Set V} (sub : L ⊆ tw.T₂) (hL : L ⊆ Paired.held K σ) : s.lift L ⊆ tw.T₂ := by
    intro x hx
    rcases s.extra L hL hx with m | m
    · exact sub m
    exact by_contra fun out => m.1.2 ⟨m.1.1,fun q => out q.1⟩
  -- The child misses the new routes.
  have one : Aside a p C (tw.col 0 ∘ col) (tw.base 0+(r+c₁)) e (paired X Y) B₁ := by
    constructor
    · intro y hy L hL
      obtain ⟨t,rfl⟩ := mem_paired.mp hy
      have kept : L ⊆ Paired.held K σ := fun _ x => (hC (hL x)).2
      rw [form t]
      exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨p.apart _ (held t) _ kept ((bars t).mono_right hL),
          (p.miss kept (keep₀ _) ((first t).symm.mono_left hL)).symm⟩,
        (p.miss kept (keep₁ _) ((last t).symm.mono_left hL)).symm⟩
    intro y hy j
    obtain ⟨t,rfl⟩ := mem_paired.mp hy
    have less : a.U.privatePath (tw.base 0+(r+c₁)+1) e (tw.col 0 (col j)) ⊆ P₀ (col j) :=
      private_mono a.U (Nat.le_succ _) _
    have far : σ.f (I t) ≠ col j := by
      rcases side with s | s
      · exact (s j t).ne'
      exact (s j t).ne
    rw [form t]
    exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨p.miss (held t) (less.trans (keep₀ _)) ((miss₀ t far).mono_right less),
        private_apart a.U he ed ((injc 0).ne far)⟩,
      private_apart a.U he ed (rings _ _).symm⟩
  cases rev : σ.rev with
  | false =>
    rw [rev] at hm pattern before
    exact ⟨_,B₁,v,hm,pattern,vm,before,routes,one⟩
  | true =>
    rw [rev] at hm pattern before
    -- The chords of the first strip, with their old routes.
    have arms : paired u w ⊆
        Finset.univ.image fun j => ({tw.band.x (tw.pick j),tw.band.y (tw.pick j)} : Chord n) := by
      intro y hy
      obtain ⟨t,rfl⟩ := mem_paired.mp hy
      exact Finset.mem_image.mpr ⟨Fin.castLE le t,Finset.mem_univ _,rfl⟩
    have fresh : ∀ y ∈ paired u w, y ∉ paired X Y := by
      intro y hy hy'
      obtain ⟨t,rfl⟩ := mem_paired.mp hy
      obtain ⟨t',eq⟩ := mem_paired.mp hy'
      have m : u t ∈ ({X t',Y t'} : Chord n) := eq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp m with h | h
      · exact off (xu t' t) h.symm
      exact off (uy t t') (Finset.mem_singleton.mp h)
    have cross : ∀ y ∈ paired X Y, ∀ y' ∈ paired u w, Disjoint (B₁ y) (tw.arm y') := by
      intro y hy y' hy'
      obtain ⟨t,rfl⟩ := mem_paired.mp hy
      rw [form t,show p.lift (σ.bar (I t).val) = _ from split _]
      exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨((tw.aside 0).cell y' (arms hy') _ (mid (soc t) (held t))).symm,
          (((tw.aside 0).arms y' (arms hy') _).mono_right
            (private_mono a.U (by omega) _)).symm⟩,
        (((tw.aside 1).arms y' (arms hy') _).mono_right (private_mono a.U (by omega) _)).symm⟩
    refine ⟨_,together (paired X Y) B₁ tw.arm,v,hm,pattern,vm,before,
      routes_together routes (tw.arms.mono arms) fresh cross,?_,?_⟩
    · intro y hy L hL
      rcases Finset.mem_union.mp hy with h | h
      · rw [together_left h]
        exact one.cell y h L hL
      rw [together_right (fresh y h),show (tw.trim.twice tr).lift L = _ from split L]
      exact (tw.aside 0).cell y (arms h) _
        (mid (fun _ x => (hC (hL x)).1) fun _ x => (hC (hL x)).2)
    intro y hy j
    rcases Finset.mem_union.mp hy with h | h
    · rw [together_left h]
      exact one.arms y h j
    rw [together_right (fresh y h)]
    exact ((tw.aside 0).arms y (arms h) (col j)).mono_right (private_mono a.U (by omega) _)

#print axioms Inside.column
#print axioms Twin.record

end GNRS.Tiles
