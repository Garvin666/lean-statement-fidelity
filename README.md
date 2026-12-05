# Lean 形式化数学：陈述保真度研究

本仓自 2026-12-05 起公开：<https://github.com/Garvin666/lean-statement-fidelity>。
公开的是过程，不是成品——先有研究，再有对外。

本仓是**研究工作区**，不是对外产品。它存在的目的是做一件具体的研究：

> Palomar 式（论文级、带 comparator 验收）的 Lean 4 形式化项目，其形式化终点
> 与论文主张之间的距离，究竟是什么、有多大、有没有被写下来。

对外仓库 [`Garvin666/lean-formalization-audit`](https://github.com/Garvin666/lean-formalization-audit)
是这个研究的一次切片，不是研究本身。

## 一、核心问题

三个可判定的问句，按顺序回答：

1. 论文的每一条数学主张，是否有一条**被内核检查的** Lean 陈述与之对应？
2. 若对应，二者是否等价？若不等价——是弱化、强化，还是换了对象？
3. 若不等价或不可复现，这个差**是否被作者写下来了**？

第 3 问是本研究的落点。前两问别人也做过（`anthropics/formal-math` 的 issue #48、#50
各自独立做过一次），第 3 问几乎没人系统化：

> 形式化总会停在论文前面。可审计的不是「停不停」，是「停在哪有没有说」。

## 二、为什么这是个真问题

`lake build` 通过 + comparator 通过，只证明了一件事：

```
proof ⊢ statement
```

没有证明：

```
statement = 论文的那句话
```

第二个命题**没有任何内核能查**——它是两个文本之间的关系，不是证明项的性质。
上游自己承认这一点，`isp-hilbert-spaces/README.md:15`：

> Lean checks the proofs, but no machine checks that Statement.lean says what the paper
> says; the file is short so that a reader can check this.

本仓接管的正是这句话。

## 三、方法

三方对照，缺一方结论就不成立：

| 方 | 材料 | 看什么 |
|---|---|---|
| 论文 | `paper.tex` / `paper.pdf` | 每条主张的原文与行号 |
| 陈述 | `Statement.lean` / `Challenge.lean` | 量词、假设、结论是否逐字对齐 |
| 内核 | `comparator.json` + 实跑输出 | 内核**真正被要求**检查了哪些声明 |

判定三态（fail closed）：

- `PASS` — 主张被检查过，且本仓能复现该检查
- `FAIL` — 陈述与主张矛盾，或复跑后不成立
- `UNDETERMINED` — 用交付物本身无法复现该主张

修饰符（不是第四态）：`PASS*`＝事实在开发内部为真但未进检查集；`UNVERIFIED`＝本轮未跑。

**证据规则**：进 `PASS` 必须同时有「本仓可复跑的命令」和「该命令的真实输出」。
跑不了的一律 `UNDETERMINED`——说出这一点本身就是产出。

## 四、边界

不做：证定理、写 tactic、评判数学重要性或新颖性、改上游、提 PR、写 LaTeX 解析器。

也不声称「项目有缺陷」。只声称「这句话在当前交付物里不可复现」——两者差别很大：
前者需要判断作者意图，后者只需要跑命令。

## 五、议程

| 阶段 | 内容 | 状态 |
|---|---|---|
| Phase 1 | 环境跑通、能读能审 | 已完成（comparator 两次 PASS，含 `ulimit` 与项目 pin 说明） |
| Phase 2 | 偏差类型学 ≥6 类 + 审计方法长文 | 进行中（2 案例 / 4 类） |
| **Phase 2.5** | **statement-gym：只写陈述，不写证明** | **进行中（rep 1–12，34 条声明；已越过「只写陈述」进入证明，理由见下）** |
| Phase 3 | 自己写：一个含非模板 headline 定理的项目过 comparator | 未开始 |

Phase 3 与前两段的差别是**能力方向**：前两段练「读声明」，第三段要「写声明」。

statement-gym 原写在 Phase 3 的过渡件里，2026-12-05 提前到 Phase 2（记为 Phase 2.5）。
两条理由：① **写陈述不需要 tactic**，不必等 TPIL/MiL 学完，没有理由拖到第 12 个月；
② 审计者若从未写过陈述，就只能从外面判断「这条陈述对不对」——那正是本仓批评别人的位置。
详见 `statement-gym/README.md`。

## 六、产出映射

| 内容 | 位置 | 是否随仓公开 |
|---|---|---|
| 本仓（研究本体：纲领 + 笔记 + 练习） | 本仓 | 是（2026-12-05 起） |
| 审计案例（可复现） | [`Garvin666/lean-formalization-audit`](https://github.com/Garvin666/lean-formalization-audit) | 是（MIT） |
| 研究笔记（含缺库记录） | `output/` | 是 |
| 陈述/证明练习 | `statement-gym/` | 是 |
| 分析报告 / 工作报告 | 本机知识库 `30-产出/` | 否 |
| 过程记忆 | `.workbuddy/memory/` | 否（已 gitignore，公开历史里也不含） |
| 上游克隆（只读） | `formal-math/` | 否（已 gitignore） |

## 七、当前状态（2026-12-05）

- **案例 2 个**：`isp-hilbert-spaces`（8 项对照，已到内核层）、`eth`（7 项，停在陈述对齐层）
- **类型学 4 类**：检查集偏差 / 形式化边界 / 工具声称 / 作者是否声明
- **脚本 3 个**：`probe.sh`（半通用）、`run-comparator.sh`、`PrintAxioms.lean`（isp 专用）
- **环境**：Windows + WSL2，Lean `v4.34.1`；源码版 comparator 已跑通，
  模板版 `lake comparator`（需 ≥ `v4.35.0-rc2`）**未验证**
- **statement-gym**：34 条声明（32 已证 / 2 `sorry`，全在 rep 1 且按设计保留），
  6 个文件从零全编 `EXIT=0`。rep 10 证出了 Mathlib 缺的 Brualdi 对称交换
  （记录见 `output/mathlib-缺库记录-拟阵对称交换.md`，只记录不提交上游）；
  rep 11 把充分方向的 `[M.Finite]` 松到 `[M.RankFinite]`，并证了这个放松是严格的；
  rep 12 证伪了存在性方向的同一放松——自建秩 1 均匀拟阵（Mathlib 无）+ 权重 `1-1/(k+1)`，
  没有最重的基

## 八、记录约定

- 每日过程 → `.workbuddy/memory/YYYY-MM-DD.md`（append-only）
- 长期事实 → `.workbuddy/memory/MEMORY.md`（就地更新）
- 上游 `formal-math/` 一律**只读**，不开 issue、不提 PR
- **每个 rep 收尾即推**（2026-12-05 定，公开仓后的默认动作）：先
  `bash statement-gym/audit-sorries.sh` 过闸，绿了再 `git push origin main`。
  不再每次问「要不要推」——问的是要不要改结论，不是要不要同步。

## 九、许可

MIT，见 `LICENSE`。`statement-gym/` 的 Lean 代码、`output/` 的笔记与本人撰写的 README
文本一体适用；引用的上游论文与 Lean 源码版权属原作者，此处仅作引证与批评之用。
