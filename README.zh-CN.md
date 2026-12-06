# Vulnology

[English](README.md) | 简体中文 · [ChainReactors Cyber 平台](https://cyber.chainreactors.cn/) · [ChainReactors 官网](https://www.chainreactors.ai)

> **漏洞不是主观判断，而是可被机器核验的定理。**

**Vulnology（漏洞学）** 是一个基于 Lean 4 的漏洞形式化系统：它把安全分析从“凭经验判断”变成“由编译器核验的数学证明”——给定真实代码或运行时证据，由机器验证漏洞是否成立，并拒绝一切缺少依据的误报与过度断言。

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

基于这一核心，**数千个 Agent 持续接力**、消耗**近 100B token**，将 MITRE CWE 5.0 编译为可机检逻辑——包含 **860** 项形式化弱点、**1,042** 条父子分类定理及其泛化失效反例边界，以及横跨 **20** 种语言与格式的 **12,186** 个源码绑定案例。任何结论唯有通过 Lean 4 内核检验才能入库：零 `sorry`，零自定义公理。[CWE 形式化库](Vulnology/CWE/)

## 沼泽之上：局限与认识论边界

> *“科学并非建立在坚实的基岩之上。其理论的宏伟大厦仿佛矗立在沼泽之上，犹如打桩筑起的建筑。木桩从上方打入沼泽，却并非直抵某种天然或‘既定’的基底。”*
> —— 卡尔·波普尔（Karl Popper），《科学发现的逻辑》

网络安全是一门**经验学科**，而非纯数学——它**没有不证自明的公理**。真实的硬件、内核、网络环境与人类规范，从来不会赐予绝对真理。

因此，Vulnology **无法确保结论在现实世界中的绝对正确**，也无法保证单次观测穷尽了所有隐藏的运行时副作用。它真正担保的是**条件可靠性（Conditional Soundness）**：在给定密码学锁定的证据与显式前提之后，**从证据到漏洞结果的推导链条严丝合缝**。当现实偏离模型时，证明会精准暴露出哪一条前提松动了，而不是用模糊措辞掩盖它。

## 快速开始

通过 Elan 安装 Lean，并准备 Python 3.10+。在仓库根目录运行 `lean` 会自动切换至锁定的 Lean 4.19.0。[Lean 安装](https://lean-lang.org/install/) · [锁定工具链](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lake build
lake exe vulnology selftest
python tests/check.py --check-inventory
python tests/check.py -j 8
```

## 验证与过度断言拒绝

形式化系统的诚实，取决于它拒绝了什么。Vulnology 以原生 Lake 工程（`lake build`）构建，并提供原生 Lean 4 验证器（`lake exe vulnology verify` / `serve`）：在宿主边界校验源码 SHA-256 摘要与字节区间，直接构造强类型内核表达式并在进程内提交 Lean 4 内核完成证明、父级 CWE 提升与公理审计。测试运行器通过 Lake 编译对应 CWE 模块，并在内核层强制核验每条证明的公理集合（支持 `--lean path/to/lean` 与 `-j N` 并发）。[测试运行器](tests/check.py)

正向证明与过度断言拒绝成对检验：`public-resource` 证明授权正确，而 `public-resource-overclaim` 仅在 Lean 拒绝“缺失授权”的伪造断言时才通过；在 `mapped-mutated-source-overclaim` 中篡改守卫逻辑的一个字节，证明同样即刻失效。[证明用例](vulnlib/cwe/proofs.json) · [拒绝用例](tests/rejections.json)

```sh
python tests/check.py public-resource public-resource-overclaim
python tests/check.py mapped-lookup-source mapped-mutated-source-overclaim
```

其他验证模式：

```sh
python tests/check.py --check-inventory        # 校验 CWE 覆盖率及 View-1000/1003 父子证明完整性
python tests/check.py --base-corpus -j 8       # 运行离线数学、迁移系统、安全与证据基础测试集
python tests/check.py --all -j 8               # 验证全部已登记的证明与拒绝用例
python tests/check.py --all-source -j 8        # 验证全部源码映射及源码拒绝用例
python tests/check.py --check-modules -j 8     # 编译检查已登记的 Lean 模块
```

## 仓库结构

- [`Vulnology/Core/`](Vulnology/Core/) — 核心验证原语（`DecidableWeakness`、内核公理审计、原生 SHA-256）。
- [`Vulnology/Adapters/`](Vulnology/Adapters/) 与 [`Vulnology/Runner/`](Vulnology/Runner/) — 强类型证据 CWE 适配器及原生 Lean 4 进程内内核验证器（`lake exe vulnology`）。
- [`Vulnology/Theories/`](Vulnology/Theories/) — 可复用 Lean 理论（迁移系统、观测语义、材料解码、溯源标注、规范约束）。
- [`Vulnology/CWE/`](Vulnology/CWE/) — 原生 Lake CWE 5.0 形式化语义模块；索引与目录元数据位于 [`vulnlib/cwe/`](vulnlib/cwe/)（[索引](vulnlib/cwe/index.json) · [目录快照](vulnlib/cwe/catalog.json) · [源码映射](vulnlib/cwe/source-mappings.json)）。
- [`tests/`](tests/) — 测试框架、[拒绝用例](tests/rejections.json)、[源码拒绝用例](tests/source-rejections.json) 与 [测试夹具](tests/fixtures/)。

## 参与贡献

领域无关的模型放在 `Vulnology/Theories/`，特定 CWE 定义与分类定理放在 `Vulnology/CWE/`，直接证据适配器放在 `Vulnology/Adapters/`。新增模块须在索引中登记，凡依赖关键前提的推导定理均须配套边界反例。

## 许可证与来源

本项目由 [ChainReactors](https://www.chainreactors.ai) 发起并采用 MIT 许可证开源（[许可证](LICENSE)）。目录快照锁定自上游 MITRE CWE 5.0（[CWE 目录](vulnlib/cwe/catalog.json)）。
