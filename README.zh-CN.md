# Vulnology

[English](README.md) | 简体中文 · [ChainReactors Cyber 平台](https://cyber.chainreactors.cn/) · [ChainReactors 官网](https://www.chainreactors.ai)

> **漏洞不是主观判断，而是可被机器核验的定理。**
>
> **Preview** — 当前版本为早期预览版，先行完成了**软件漏洞**部分的形式化。Vulnology 面向的是完整的漏洞领域，相关形式化工作仍在持续推进中。

Vulnology 是由 [ChainReactors](https://www.chainreactors.ai) 打造的 Lean 4 漏洞形式化系统，用内核级证明取代自然语言描述与启发式猜测。在消耗**近 100B token**、由**数千个 Agent 接力攻坚**之后，它将人类编写的漏洞分类体系锻造成不可妥协的机器逻辑——每一类弱点都是作用于系统行为的精确谓词，每一条分类推导都由定理确立并配以前提失效的分离边界，每一条指向真实目标的断言都由精确字节与密码学摘要锁定，并交由 Lean 内核裁决。

## 已在 ChainReactors Cyber 平台上线

Vulnology 的漏洞形式化验证能力**已在 [ChainReactors Cyber 平台](https://cyber.chainreactors.cn/)正式上线**。原始证据直接接入 Lean 4 CWE 定义——逐条核验条件、在 Lean 内核中完成定理证明（并经 `nanoda` 独立复核）、锁定 Q.E.D. 结论，再沿 CWE 体系向上完成严格归类推导：

![Vulnology 在 ChainReactors Cyber 平台中运行的形式化漏洞证明图](assets/cyber-vulnology.gif)

## 大规模锻造：近 100B token，数千个 Agent 接力完成

以纯手工方式形式化整个漏洞宇宙几乎难以想象。Vulnology 经历了**数千个 Agent 持续接力**、消耗**近 100B token** 的高强度演化——建模、证明父子推导、构造前提失效反例、绑定真实材料，并让 Lean 4 内核无情否决每一个漏洞缺口、过度断言与逻辑捷径。任何结论唯有通过内核检验才能进入库中：零 `sorry`，零自定义公理。

## 漏洞的形式化演算

安全推理始于状态、迁移与不变式，而非表层模式匹配。在迁移系统核心中，漏洞是一条将系统拖出安全边界的有限执行路径：

```lean
def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final
```

一条可达反例足以击穿系统；一条经证明的不变式则能封死所有有限未来。将定理落到具体系统上，必须给出显式的精化关系或源码绑定证明义务——没有隐含假设，也没有含糊其辞。[迁移系统](vulnlib/theories/transition-system.lean)

MITRE CWE 5.0 通常被当作一部自然语言百科全书来阅读。作为首个预览里程碑，Vulnology 先行将软件漏洞体系编译为可机检逻辑（累计 **860** 项形式化弱点）：跨 CWE 层级视图的 **1,042** 条父子分类定理与泛化失效分离边界，以及横跨 **20** 种语言与格式的 **12,186** 个源码绑定验证案例。其余漏洞领域的内核级形式化工作仍在持续推进中。[CWE 形式化库](vulnlib/cwe/)

## 沼泽之上：局限与认识论边界

> *“科学并非建立在坚实的基岩之上。其理论的宏伟大厦仿佛矗立在沼泽之上，犹如打桩筑起的建筑。木桩从上方打入沼泽，却并非直抵某种天然或‘既定’的基底。”*
> —— 卡尔·波普尔（Karl Popper），《科学发现的逻辑》

网络安全本质上是一门**经验学科**，而非纯数学——它**没有不证自明的公理**。真实的硬件、内核、网络环境与人类编写的规范，从来不会赐予绝对真理。

因此，Vulnology **无法确保结论在现实世界中的绝对正确**，也无法保证单次观测穷尽了所有隐藏的运行时副作用。Lean 4 内核真正担保的是**条件可靠性（Conditional Soundness）**：在给定密码学锁定的证据与显式前提之后，**从证据到漏洞结果的推导链条严丝合缝**——每一步推理皆受检验，每一条假设被迫显性化，每一次无据跨越都会被当场否决。当现实偏离模型时，形式化证明不会用模糊措辞掩盖它，而是精准暴露出究竟是哪一根木桩松动了。

## 快速开始

通过 Elan 安装 Lean，并准备 Python 3.10+。在仓库根目录运行 `lean` 时，将依据锁定工具链自动切换至 Lean 4.19.0。[Lean 安装](https://lean-lang.org/install/) · [锁定工具链](lean-toolchain)

```sh
git clone https://github.com/chainreactors/vulnology.git
cd vulnology
lean vulnlib/theories/transition-system.lean
python tests/check.py --check-inventory
python tests/check.py -j 8
```

## 证明测试与过度断言拒绝

形式化系统的诚实，取决于它拒绝了什么。测试运行器会预编译 `CWE.Material` 与 `CWE.Provenance`，按声明的依赖图组装理论，对源码绑定用例校验 SHA-256 摘要与精确字节区间，并在干净的 Lean 编译器进程中逐条裁决。可通过 `--lean path/to/lean` 指定外部编译器路径，通过 `-j N` 并发执行。[测试运行器](tests/check.py)

默认冒烟套件同时检验正反两面：`public-resource` 证明系统不存在不当授权，而 `public-resource-overclaim` 仅在 Lean 拒绝“缺失授权”的伪造断言时才算通过。真实目标遵循同样铁律——在 `mapped-mutated-source-overclaim` 中篡改守卫逻辑的一个字节，证明即刻失效。[证明用例](vulnlib/cwe/proofs.json) · [拒绝用例](tests/rejections.json)

```sh
python tests/check.py public-resource public-resource-overclaim
python tests/check.py mapped-lookup-source mapped-mutated-source-overclaim
```

其他验证模式：

```sh
python tests/check.py --check-inventory        # 校验 CWE 覆盖率及 View-1000/1003 父子证明完整性
python tests/check.py --base-corpus -j 8       # 运行离线数学、迁移系统、安全与证据基础测试集
python tests/check.py --all -j 8               # 验证全部已登记的证明与拒绝用例
python tests/check.py --all-source -j 8        # 验证全部已登记的源码映射及源码拒绝用例
python tests/check.py --check-modules -j 8     # 编译检查已登记的 Lean 模块
```

## 仓库结构

- 面向迁移系统、观测语义、材料解码、溯源标注与规范约束的可复用 Lean 理论：[`vulnlib/theories/`](vulnlib/theories/)
- CWE 5.0 形式化语义库，将目录条款关联到 Lean 谓词、父子分类定理、模块依赖与源码绑定映射：[`vulnlib/cwe/`](vulnlib/cwe/) · [索引](vulnlib/cwe/index.json) · [目录快照](vulnlib/cwe/catalog.json) · [源码映射](vulnlib/cwe/source-mappings.json)
- 验证框架、过度断言拒绝测试集，以及覆盖 20 种语言与格式的真实源码夹具：[`tests/`](tests/) · [拒绝用例](tests/rejections.json) · [源码拒绝用例](tests/source-rejections.json) · [测试夹具](tests/fixtures/)

## 参与贡献

领域无关的模型与引理请放在 `vulnlib/theories/`，特定 CWE 的定义与分类定理放在 `vulnlib/cwe/`。新增模型须在索引中登记源文件与依赖；凡是依赖关键前提的推导定理，均应配套一条分离边界用例，明确展示前提失效时的行为。

## 许可证与来源

Vulnology 代码采用 MIT 许可证。目录快照锁定自上游 MITRE CWE 5.0 发布版本。[许可证](LICENSE) · [CWE 目录](vulnlib/cwe/catalog.json)
