# Mathlib 缺库记录：拟阵的 Brualdi 对称交换

> 记录时间 2026-12-05 · mathlib @ `d13f23b7` · Lean `v4.34.1`
> 来源：`statement-gym` 的 rep 10（`statement-gym/SymmExchange.lean`）
> **状态：只记录，不提交。** 本仓对上游一律只读，不开 issue、不提 PR。

## 一句话

Mathlib 有单向的 `IsBase.exchange`，没有**对称交换**：由 `a ∈ A \ C` 只能得到
`A - a + b` 是基，得不到「同一个 `b` 使 `C - b + a` 也是基」。本仓有后者，
59 行、无任何有限性假设、只依赖三条标准公理。

## 一、缺口

要的陈述：

```lean
theorem exists_symmExchange {M : Matroid α} {A C : Set α} (hA : M.IsBase A) (hC : M.IsBase C)
    {a : α} (ha : a ∈ A \ C) :
    ∃ b ∈ C \ A, M.IsBase (insert a (C \ {b})) ∧ M.IsBase (insert b (A \ {a}))
```

Mathlib 有的是 `Mathlib/Combinatorics/Matroid/Basic.lean:395`：

```lean
theorem IsBase.exchange {e : α} (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hx : e ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, M.IsBase (insert y (B₁ \ {e}))
```

差别只在合取项：它给出 `A - a + b`；剩下的 `C - b + a` 没有。这不是笔误式的遗漏，
是公理单向性的直接反映——基交换公理本身只说「换进来一个、换出去一个」，不说同一对
元素在两个方向上同时可换。

**为什么单向不够**（rep 9 实测，见 `MatroidWeightFinite.lean` 的 docstring）：证
「交换局部最优 ⇒ 全局最优」时，取对称差最重的元素 `z`。若 `z ∈ B \ B₀`，换进 `B`
成立；若 `z ∈ B₀ \ B`，唯一可用的交换是把它换成更轻的元素，新基反而更轻，不违反任何
条件。等权情形同样卡在这里。所以 `z` 落在哪边决定论证成败，而 `IsBase.exchange`
只保证其中一边。

`Mathlib/` 全库无此定理：

```bash
grep -rin "brualdi\|symmetric exchange\|symmExchange" Mathlib/     # 无输出
```

## 二、我们手上的

| 项 | 值 |
|---|---|
| 文件 | `statement-gym/SymmExchange.lean`（116 行，0 `sorry`） |
| 陈述 + 证明 | 59 行有效代码 |
| 假设 | 无 `[M.Finite]`、无 `[M.RankFinite]`、无 rank、无归纳 |
| 公理依赖 | `propext`、`Classical.choice`、`Quot.sound`——无 `sorryAx` |

公理检查的原始输出：

```
'StatementGym.exists_symmExchange' depends on axioms: [propext, Classical.choice, Quot.sound]
```

证明的全部外部输入都是 Mathlib 现成的：

| 用到的引理 | 位置 |
|---|---|
| `IsBase.fundCircuit_isCircuit` | `Matroid/Circuit.lean:272` |
| `Indep.mem_fundCircuit_iff` | `Matroid/Circuit.lean:262` |
| `IsCircuit.mem_closure_sdiff_singleton_of_mem` | `Matroid/Circuit.lean:363` |
| `IsBase.exchange_base_of_notMem_closure` | `Matroid/Closure.lean:448` |
| `Indep.isBase_of_ground_subset_closure` | `Matroid/Closure.lean:433` |
| `Indep.notMem_closure_iff` | `Matroid/Closure.lean:387` |

论证只有一句数学：**基本回路 `F = fundCircuit a C` 的其余部分不可能整体落在超平面
`M.closure (A \ {a})` 里**——若落在里面，`a` 作为回路上的点也在里面，与
`a ∉ M.closure (A \ {a})` 矛盾。取那个落在外面的 `b`，两个方向同时成立。

## 三、若要送进 Mathlib

以下是给「将来真要走这条流程的人」的清单，本仓不做。

- **落点**：`Mathlib/Combinatorics/Matroid/Circuit.lean`——证明用到 `fundCircuit`，
  而 `Circuit.lean` 已经 import 了 `Closure.lean`，不需要动 import 图。
- **命名**：建议 `IsBase.exists_symmExchange`。与同目录既有的
  `IsBase.exchange_base_of_notMem_closure`（同样含 camelCase 片段）风格一致；
  Mathlib 的 snake_case 偏好在这里会让名字长到读不出结构，可交由 reviewer 定。
- **形式**：`Set α` 版本即可，`Finset` 版本由调用方转——本仓的
  `isMaxWeight_of_exchange` 就是这么用的。
- **要过的关**：docstring（Mathlib 强制）、`unused arguments` lint、
  `theorem`/`lemma` 的选择、以及一条 reviewer 大概率会问的问题——
  「为什么不走交替路径？」答案是交替路径要做路径长度归纳，而基本回路论证一步到位。
- **工作量估计**：把 `namespace StatementGym` 换成 `namespace Matroid`、按 mathlib
  风格重排 docstring 即可，证明体不用改。

## 四、为什么不提交

三条，按重要性排：

1. **本仓对上游只读**（2026-12-05 定调，见根 `README.md`）：不开 issue、不提 PR。
   这条规矩是为研究服务的——研究需要把上游当**样本**看，一旦开始改样本，样本就没了。
2. **Mathlib 不是本仓的贡献对象**。本仓的问题意识是「论文主张 ↔ Lean 陈述 ↔ 内核检查」
   三方对照；这条定理是那个过程的副产品，不是研究的结论。
3. **提交是人的决定**，不是工作流的默认动作。若要提交，须另起分支或另起仓，
   按 Mathlib 的贡献流程走。

## 五、复现

```bash
cd "D:/Github/anthropicsformal-math（Lean 形式化数学）​"
bash statement-gym/check.sh statement-gym/SymmExchange.lean      # EXIT=0，无 warning
```

公理检查（临时文件，跑完即删）：

```lean
import SymmExchange
#print axioms StatementGym.exists_symmExchange
```
