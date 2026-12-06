# Vulnology

[English](README.md) | 简体中文 · [ChainReactors Cyber 平台](https://cyber.chainreactors.cn/) · [ChainReactors 官网](https://www.chainreactors.ai)

> *“科学并非建立在坚实的基岩之上。其理论的宏伟大厦仿佛矗立在沼泽之上，犹如打桩筑起的建筑。木桩从上方打入沼泽，却并非直抵某种天然或‘既定’的基底。”*
> —— 卡尔·波普尔（Karl Popper），《科学发现的逻辑》

> **漏洞不是主观判断，而是可被机器核验的定理。**

**Vulnology（漏洞学）** 是一个原生 Lean 4 漏洞形式化系统：它把安全分析从“凭经验判断”变成“由编译器核验的数学证明”——给定真实代码或运行时证据，由 Lean 4 内核验证漏洞是否成立，并拒绝一切缺少依据的误报与过度断言。

> **Preview** — 当前为早期预览版，先行完成了软件漏洞部分的形式化，其余漏洞领域的工作仍在持续推进中。

## 已在 ChainReactors Cyber 平台上线

这套形式化验证引擎**已在 [ChainReactors Cyber 平台](https://cyber.chainreactors.cn/)正式上线**。原始证据直接接入 Lean 4 CWE 定义——逐条核验条件、在 Lean 内核中完成定理证明（并经 `nanoda` 独立复核）、锁定 Q.E.D. 结论，再沿 CWE 体系向上完成归类推导：

![Vulnology 在 ChainReactors Cyber 平台中运行的形式化漏洞证明图](assets/cyber-vulnology.gif)

## 漏洞的形式化演算

Vulnology 不依赖表层模式匹配，而是通过状态、迁移与不变式刻画系统行为。在迁移系统核心中，漏洞是一条将系统拖出安全边界的有限执行路径：

```lean
def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final
```

一条可达反例足以击穿系统；一条经证明的不变式则能封死所有有限未来。[迁移系统](Vulnology/Theories/TransitionSystem.lean)

基于这一核心，**数千个 Agent 持续接力**、消耗**近 100B token**，将 MITRE CWE 5.0 编译为可机检逻辑——包含 **860** 项形式化弱点（完整覆盖 View-1000 与 View-1003 全部 **844/844** 个软件 CWE）、**1,042** 条父子分类定理及其泛化失效反例边界，以及 **10,115** 条原生 Lean 4 正向证明、过度断言拒绝与基础语料测试。任何结论唯有通过 Lean 4 内核检验才能入库：零 `sorry`，零自定义公理。[CWE 形式化库](Vulnology/CWE/)

## 沼泽之上：局限与认识论边界

网络安全是一门**经验学科**，而非纯数学——它**没有不证自明的公理**。真实的硬件、内核、网络环境与人类规范，从来不会赐予绝对真理。

因此，Vulnology **无法确保结论在现实世界中的绝对正确**，也无法保证单次观测穷尽了所有隐藏的运行时副作用。它真正担保的是**条件可靠性（Conditional Soundness）**：在给定密码学锁定的证据与显式前提之后，**从证据到漏洞结果的推导链条严丝合缝**。当现实偏离模型时，证明会精准暴露出哪一条前提松动了，而不是用模糊措辞掩盖它。

## 快速开始

通过 Elan 安装 Lean；在仓库根目录运行 `lake` 会自动切换至锁定的 Lean 4.19.0——无需 Python 或任何外部构建封装。[Lean 安装](https://lean-lang.org/install/) · [锁定工具链](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lake build       # 构建原生验证器可执行文件（默认目标）
lake test        # 编译 Smoke/Corpus，运行 SHA-256 与 50 项内核验证用例
lake lint        # 审计零 sorry/axiom/unsafe、内核公理足迹与 CWE 清单
```

通过 `lake exe` 调用原生 Lean 4 进程内内核验证器：

```sh
lake exe vulnology list                          # 列出支持的 CWE、验证模式与父级提升链
lake exe vulnology verify evidence.json          # 验证单条 JSON 证据（也支持 stdin）
lake exe vulnology serve < requests.jsonl        # 常驻 JSONL 模式（.olean 仅加载一次）
```

示例：

```sh
echo '{"cwe":"CWE-862","evidence":{"in_scope":true,"required":true,"intended":false,"specified":false,"effective":true,"check":null}}' \
  | lake exe vulnology verify
# -> verdict: "proved", lifted_parents: ["CWE-285", "CWE-284"]
```

作为 Lake 依赖在其他 Lean 4 工程中引入（`lakefile.toml`）：

```toml
[[require]]
name = "vulnology"
git = "https://github.com/chainreactors/vulnology.git"
rev = "main"
```

## 验证与过度断言拒绝

形式化系统的诚实，取决于它拒绝了什么。Vulnology 完全由 Lean 4 官方构建系统 **Lake**（[`lakefile.toml`](lakefile.toml)）原生组织：

- **`lake exe vulnology`**：原生 Lean 4 进程内内核验证器（`verify` / `serve` / `list`，支持 `--base-dir` 校验源码 SHA-256 摘要与字节区间）——将结构化证据直接编码为强类型内核表达式（覆盖 12 组 CWE 适配器，含 `TransitionSystem.Runs` 竞态/TOCTOU 与 UAF/Double-Free 轨迹见证），提交 Lean 4 C++ 内核完成证明、父级 CWE 自动提升与内核公理审计。
- **`lake test`**：Lake 原生测试驱动（[`VulnologyTests/Main.lean`](VulnologyTests/Main.lean)）——自动编译校验 [`VulnologyTests/Corpus.lean`](VulnologyTests/Corpus.lean) 与 [`VulnologyTests/Smoke.lean`](VulnologyTests/Smoke.lean)（正向定理及 `expect_proof_error` 过度断言拒绝），并运行 FIPS SHA-256 向量与全部 50 项端到端直接证据内核验证用例。
- **`lake lint`**：Lake 原生审计驱动（[`VulnologyTests/Lint.lean`](VulnologyTests/Lint.lean)）——扫描全部 Lean 源文件零 `sorry`/`axiom`/`unsafe`，在内核中审计 `Vulnology.Core` 与 `Vulnology.Adapters` 公理足迹，并核验 MITRE CWE View-1000/1003 覆盖率清单与 README 本地链接完整性。

全库编译命令（默认 `lake build` 仅编译验证器及其适配器）：

```sh
lake build Vulnology                      # 全量编译 2,550+ 个 CWE 5.0 形式化语义模块
lake build VulnologyExamples              # 编译独立的具象示例库
lake build VulnologyTests                 # 全量编译全部 10,115 条原生 Lean 证明与拒绝测试
```

## 仓库结构

- [`lakefile.toml`](lakefile.toml) — 原生 Lake 工程配置（`Vulnology`、`VulnologyExamples`、`VulnologyTests`、`vulnology`、`testDriver`、`lintDriver`）。
- [`Vulnology/Core/`](Vulnology/Core/) — 核心验证原语（`DecidableWeakness`、`of_witness_true`、内核公理审计、原生 SHA-256）。
- [`Vulnology/Adapters/`](Vulnology/Adapters/) 与 [`Vulnology/Runner/`](Vulnology/Runner/) — 强类型证据 CWE 适配器（12 组、32 个直验 / 39 个含父级提升 CWE）及原生 Lean 4 进程内内核验证器（`lake exe vulnology`）。
- [`Vulnology/Theories/`](Vulnology/Theories/) — 可复用 Lean 理论（迁移系统、观测语义、材料解码、溯源标注、规范约束）。
- [`Vulnology/CWE/`](Vulnology/CWE/) 与 [`Vulnology/Mod/`](Vulnology/Mod/) — 纯原生 Lake CWE 5.0 形式化语义模块。
- [`VulnologyExamples/`](VulnologyExamples/) — 独立 Lake 库，存放具象测试样例，与核心定义解耦。
- [`VulnologyTests/`](VulnologyTests/) — 纯原生 Lake 测试与审计库（`Main.lean`、`Lint.lean`、`Assert.lean`、`Corpus/`、`Proofs/`、`Rejections/`、`Smoke.lean`）。
- [`vulnlib/cwe/`](vulnlib/cwe/) — 静态 MITRE CWE 5.0 [目录快照](vulnlib/cwe/catalog.json)与 View-1000/1003 覆盖率审计清单（[Inventory](vulnlib/cwe/inventory.json)）。

## 参与贡献

领域无关的模型放在 `Vulnology/Theories/`，特定 CWE 定义与分类定理放在 `Vulnology/CWE/`，直接证据适配器放在 `Vulnology/Adapters/`，具象样例放在 `VulnologyExamples/`，正/反例测试放在 `VulnologyTests/`。凡依赖关键前提的推导定理均须配套边界反例，提交前运行 `lake test && lake lint` 校验。

## 许可证与来源

本项目由 [ChainReactors](https://www.chainreactors.ai) 发起并采用 [PolyForm Noncommercial License 1.0.0](LICENSE) 许可证发布（仅限非商业用途；如需商业授权，请联系 [ChainReactors](https://www.chainreactors.ai)），必备版权声明见 [NOTICE](NOTICE)。目录快照锁定自上游 MITRE CWE 5.0（[CWE 目录](vulnlib/cwe/catalog.json)）。
