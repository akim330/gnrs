module

public import Proofs.Combinatorics.GNRSFlatRect
public import Proofs.Combinatorics.GNRSFlatTarget
public import Proofs.Combinatorics.GNRSBendES

/-!
# Disjoint spokes from the top of a square to the disk ports

Follow each vertical column upwards. Before leaving the disk it
must hit a port. Using more columns than ultimately needed allows
Erdős–Szekeres to order the chosen ports, up to a single reflection,
without having to reconstruct the whole boundary permutation.
-/

@[expose] public section

namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {w h m n x y : ℕ}
  {M : Mesh G w h} {D Z : Set V} {g : Fin m → V}

/-- The number of candidate rays, and the span of the inner square
including n unused columns on either side. -/
def rayCount (n : ℕ) := (n-1)*(n-1)+1
def side (n : ℕ) := 2*n+rayCount n

/-- Everything needed in order to place the cylinder around the
chosen columns. The spokes end inside row y and do not enter deeper
rows. -/
structure Spokes (M : Mesh G w h) (D : Set V) (g : Fin m → V) (x y n : ℕ) where
  size : 4 ≤ n
  width : x+side n < w
  height : y+side n < h
  safe : M.rect x (x+side n) y (y+side n) ⊆ D \ range g
  col : Fin n → ℕ
  low : ∀ j, x+n ≤ col j
  high : ∀ j, col j < x+n+rayCount n
  inc : StrictMono col
  port : Fin n → Fin m
  order : StrictMono port ∨ StrictAnti port
  path : Fin n → Set V
  inside : ∀ j, path j ⊆ D
  bound : ∀ j, path j ⊆ M.rect (col j) (col j) 0 y
  conn : ∀ j, (G.induce (path j)).Connected
  hit : ∀ j, (M.cell (col j) y ∩ path j).Nonempty
  leads : ∀ j, g (port j) ∈ path j

/-- Any connected path leaving the disk and avoiding the exceptional
vertices already reaches a port inside the disk. -/
theorem Disk.ray (disk : Disk G Z D g G) {U : Set V} {a b : V}
    (conn : (G.induce U).Connected) (free : Disjoint U Z)
    (start : a ∈ U) (ha : a ∈ D) (stop : b ∈ U) (hb : b ∉ D) :
    ∃ i, Via G (U ∩ D) a (g i) := by
  by_contra! no
  have reach : Via G (U ∩ D) a b := by
    apply propagate conn start (Via.refl _ (show a ∈ U ∩ D from ⟨start,ha⟩)) _ stop
    intro u _ v hv e p
    have off : u ∉ range g := by
      rintro ⟨i,rfl⟩
      exact no i p
    have hit := disk.closed _ p.finish.2 off _ (Set.disjoint_left.mp free hv) e
    exact p.step ⟨hv,hit.1⟩ e
  exact hb reach.finish.2

/-- Use columns x+n through x+n+rayCount n−1 as candidates. -/
theorem spokes (disk : Disk G Z D g G) (size : 4 ≤ n)
    (width : x+side n < w) (height : y+side n < h)
    (safe : M.rect x (x+side n) y (y+side n) ⊆ D \ range g) {t : ℕ} (ty : t ≤ y)
    (exit : ∀ c, x ≤ c → c ≤ x+side n → Disjoint (M.cell c t) D)
    (free : ∀ c, x ≤ c → c ≤ x+side n → Disjoint (M.rect c c t y) Z) :
    Nonempty (Spokes M D g x y n) := by
  let col (j : Fin (rayCount n)) := x+n+j.val
  have lo (j) : x ≤ col j := by unfold col; omega
  have hi (j) : col j ≤ x+side n := by unfold side col; omega
  have cw (j) := lt_of_le_of_lt (hi j) width
  have yh : y < h := by omega
  have inc : StrictMono col := by intro i j ij; unfold col; omega
  have reach (j) : ∃ i U, U ⊆ M.rect (col j) (col j) t y ∩ D ∧
      (G.induce U).Connected ∧ (M.cell (col j) y ∩ U).Nonempty ∧ g i ∈ U := by
    obtain ⟨a,ha⟩ := Disc.inhabited (M.conn (cw j) yh)
    obtain ⟨b,hb⟩ := Disc.inhabited (M.conn (cw j) (lt_of_le_of_lt ty yh))
    have ad := (safe (M.sub_rect (lo j) (hi j) le_rfl (by omega) ha)).1
    have bd := Set.disjoint_left.mp (exit _ (lo j) (hi j)) hb
    obtain ⟨i,U,s,c,u,v⟩ := disk.ray (M.rect_conn le_rfl (cw j) ty yh)
      (free _ (lo j) (hi j)) (M.sub_rect le_rfl le_rfl ty le_rfl ha) ad
      (M.sub_rect le_rfl le_rfl le_rfl ty hb) bd
    exact ⟨i,U,s,c,⟨a,ha,u⟩,v⟩
  choose port U sub conn hit end' using reach
  have inj : Function.Injective (fun i => (port i).val) := by
    intro i j eq
    have same := Fin.ext eq
    by_contra ne
    have diff := inc.injective.ne ne
    have dis := M.rect_dis (l := col i) (l' := col j) (t := t) (t' := t)
      (cw i) yh (cw j) yh (by omega)
    exact Set.disjoint_left.mp dis (sub i (end' i)).1
      (sub j (show g (port i) ∈ U j by rw [same]; exact end' j)).1
  have large : (n-1)*(n-1) < Fintype.card (Fin (rayCount n)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  have use (e : Fin n → Fin (rayCount n)) (sorted : StrictMono (col ∘ e))
      (order : StrictMono (port ∘ e) ∨ StrictAnti (port ∘ e)) :
      Nonempty (Spokes M D g x y n) :=
    ⟨⟨size,width,height,safe,col ∘ e,fun i => Nat.le_add_right _ _,
      fun i => Nat.add_lt_add_left (e i).isLt _,sorted,port ∘ e,order,U ∘ e,
      fun i _ h => (sub (e i) h).2,
      fun i _ h => M.rect_mono le_rfl le_rfl (Nat.zero_le t) le_rfl (sub (e i) h).1,
      fun i => conn (e i),fun i => hit (e i),fun i => end' (e i)⟩⟩
  rcases Bend.finite_es _ _ inc.injective inj (show 1 ≤ n by omega) (show 1 ≤ n by omega)
      large with ⟨e,sorted,mono⟩ | ⟨e,sorted,anti⟩
  · exact use e sorted (.inl (fun _ _ h => mono h))
  exact use e sorted (.inr (fun _ _ h => anti h))

end GNRS.Flat
