module

public import Proofs.Combinatorics.GNRSWidthRoute
public import Proofs.Combinatorics.GNRSWidthAvoidEngine

/-!
# The separator engine on the recording tree

Use the branch-independent arrival lists of the finite retirement
schedule. Reservation names are the depths of their launches.
Each launch uses the recording station of the incoming adhesion,
with the designated singleton at the root. For a terminal singleton
the actual column is already available in its final original bag.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset Branch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k r : ℕ} {l : V → V → ℝ}
  {D : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display D l h k a)
  (C : Setup k (perScale k a) r (coverBound k) (unit k a) (orderUnit k a))


/-- The slot budget depends only on the maximum number of arriving
reservations. In particular it is independent of the path length. -/
theorem separator_engine (budget : Schedule.capacity (max 1 k) ≤ r) :
    P.SeparatorEngine C.a C.slots := by
  unfold SeparatorEngine
  intro metric W o ho K Q free
  let _ := P.metric
  obtain ⟨T⟩ := room P.H
  obtain ⟨old,capacity,arrival⟩ := Decomposition.arrivals W P.gc P.hl ho K
  let time := fun b => (D.chain b).depth
  let B := fun b => P.record (D.launchSet o b)
  let data (b : Fin (n+1)) (A F : Plot ℕ C T) :=
    ∃ U, Plot.Ticket (old b) (time b) (B b) (Q b) A U F
  have fresh (b : Fin (n+1)) : time b ∉ old b := by
    obtain ⟨x,hx⟩ := W.bag_nonempty P.gc b
    have agree := arrival b x hx _ le_rfl
    rw [(D.chain b).tip] at agree
    rw [agree, ((D.chain b).route W P.gc P.hl hx ho).mem_old (Nat.le_succ _)]
    exact fun h => (lt_irrefl (time b)) h.1
  have rules : Rules P.tree data := by
    intro b A face
    have within : D.launchSet o b ⊆ D.bag b := by
      rw [Decomposition.launchSet]
      split
      · rename_i hb
        rw [hb]
        exact Set.singleton_subset_iff.mpr ho
      · rename_i hb
        exact fun _ hz => ((Decomposition.input_iff hb).mp hz).1
    have sub : B b ⊆ A.face := by rw [face]; exact P.record_mono within
    obtain ⟨U,F,whole,station,ticket⟩ := Plot.ticket (P.station within) sub
      ((capacity b).trans budget) (fresh b) (free b)
    refine ⟨F,whole,?_,ticket.before.trans ticket.after,U,ticket⟩
    intro hb
    rw [station,Decomposition.launchSet,ite_eq_right hb,P.input]
  obtain ⟨F,A,ok⟩ := Branch.solve rules
  choose U tickets using fun b => show
    ∃ U, Plot.Ticket (old b) (time b) (B b) (Q b) (A b) U (F b) from (ok b).schedule
  obtain ⟨L,good,test⟩ := P.extract (C := C) ok
  refine ⟨L,good,?_⟩
  intro i j x hx y hy path R s a' t u _ st atime td tu un ur outside z hz p d ρ pos small chance
  let v := min u path.depth
  have tv : t ≤ v := le_min tu td
  have vd : v ≤ path.depth := min_le_right _ _
  have step : ∀ w < v, Child P.tree (path.node w) (path.node (w+1)) :=
    fun w wv => path.step w (wv.trans_le vd)
  have named (w : ℕ) (wv : w ≤ v) : time (path.node w) = w :=
    path.depth_node (wv.trans vd)
  have live (w : ℕ) (aw : a' < w) (wv : w ≤ v) : a' ∈ old (path.node w) := by
    have wd := wv.trans vd
    have eq : old (path.node w) = R.old K w := arrival i x hx w wd
    rw [eq,R.mem_old (wd.trans (Nat.le_succ _))]
    exact ⟨aw,(wv.trans (min_le_left _ _)).trans ur⟩
  have out : ¬ P.tree.Below j (path.node t) :=
    fun h => outside (Relation.ReflTransGen.trans h (path.below st td))
  have here : Sum.inl z ∈ P.tree.bag (path.node v) :=
    P.true_mem.mpr (path.route_member W P.gc P.hl hx ho un hz)
  have there : Sum.inl y ∈ P.tree.bag j := P.true_mem.mpr hy
  have lip : |P.H (.inl p) - P.H (.inl z)| ≤ P.D (.inl p) (.inl z) := by
    rw [P.D_true]
    exact P.lip p z
  obtain ⟨e,f,df⟩ := small
  have size : d ≤ T.size := by
    rw [← P.D_true e f] at df
    exact df.trans (T.diam _ _)
  rw [← P.D_true p z]
  apply test 0
  exact root_test ok tickets step live atime tv named here there out lip pos size chance

end GNRS.Width.Display
