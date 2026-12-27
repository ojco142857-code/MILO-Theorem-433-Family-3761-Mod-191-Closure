import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MILO.Codigo05.Bloque1

abbrev GZ (s : ℕ) := ZMod s × ZMod s

def gm {s : ℕ} (z w : GZ s) : GZ s :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gpAux {s : ℕ} : ℕ → GZ s → ℕ → GZ s → GZ s
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gpAux fuel (gm b b) (e / 2) (if e % 2 = 1 then gm acc b else acc)

def gp {s : ℕ} (z : GZ s) (e : ℕ) : GZ s :=
  gpAux 8 z e (1, 0)

def h5_191 : GZ 191 := (15, 106)
def h17_191 : GZ 191 := (179, 95)
def h3761_191 : GZ 191 := (71, 58)

def fila3761 (a : Fin 8) (idx : Fin 4) : ZMod 191 :=
  match a.val, idx.val with
  | 0, 0 => 128 | 0, 1 => 183 | 0, 2 => 8   | 0, _ => 63
  | 1, 0 => 59  | 1, 1 => 84  | 1, 2 => 133 | 1, _ => 39
  | 2, 0 => 114 | 2, 1 => 45  | 2, 2 => 162 | 2, _ => 152
  | 3, 0 => 114 | 3, 1 => 120 | 3, 2 => 143 | 3, _ => 128
  | 4, 0 => 59  | 4, 1 => 117 | 4, 2 => 117 | 4, _ => 59
  | 5, 0 => 128 | 5, 1 => 143 | 5, 2 => 120 | 5, _ => 114
  | 6, 0 => 152 | 6, 1 => 162 | 6, 2 => 45  | 6, _ => 114
  | _, 0 => 39  | _, 1 => 133 | _, 2 => 84  | _, _ => 59

private theorem sin_rel_3761 :
    ∀ a : Fin 8, ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∀ s1 s2 s3 : Bool,
        let e1 : ZMod 191 := if s1 then 1 else -1
        let e2 : ZMod 191 := if s2 then 1 else -1
        let e3 : ZMod 191 := if s3 then 1 else -1
        (e3 * fila3761 a l ≠ e2 * fila3761 a j + e1 * fila3761 a i) ∧
        (e3 * fila3761 a l ≠ e2 * fila3761 a j - e1 * fila3761 a i) ∧
        (e2 * fila3761 a j + e3 * fila3761 a l ≠ 2 * (e1 * fila3761 a i)) ∧
        (e3 * fila3761 a l - e2 * fila3761 a j ≠ 2 * (e1 * fila3761 a i)) := by
  decide

/-- 2. Cierre completo de `c = 3` y `c = 4` en `L = 5^a · 17 · 3761` (`ZMod 191`, `768` relaciones). -/
theorem cierre_c_ge_3_familia_3761_mod191
    (a : Fin 8) (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (s1 s2 s3 : Bool) (d : ZMod 191) :
    let v1 : ZMod 191 := (if s1 then 1 else -1) * fila3761 a i
    let v2 : ZMod 191 := (if s2 then 1 else -1) * fila3761 a j
    let v3 : ZMod 191 := (if s3 then 1 else -1) * fila3761 a l
    ¬ (v2 = v1 - d ∧ v3 = v1 + d) ∧
    ¬ (v2 = d - v1 ∧ v3 = d + v1) ∧
    ¬ (d = v2 - v1 ∧ v3 = v2 + v1) ∧
    ¬ (v3 = v2 - v1 ∧ d = v2 + v1) := by
  dsimp only
  obtain ⟨ht1a, ht1b, ht2a, ht2b⟩ := sin_rel_3761 a i j l hij hil hjl s1 s2 s3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hdm, hdp⟩; apply ht2a; linear_combination hdm + hdp
  · rintro ⟨hdm, hdp⟩; apply ht2b; linear_combination hdp - hdm
  · rintro ⟨_, hdp⟩; exact ht1a hdp
  · rintro ⟨hdm, _⟩; exact ht1b hdm

#print axioms cierre_c_ge_3_familia_3761_mod191

end MILO.Codigo05.Bloque1
