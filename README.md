# The boundary effect in circular and linear parking with multiple choices

## Original statement

Characterize the circular preferences, conditioned on vacancy $j$, whose ordered tuples and parking trajectories avoid crossing $j$. To cut the circle, give $j$ rank zero and label its successive clockwise neighbours $1,\ldots,n$. A tuple avoids the cut when all its choices have positive and strictly increasing ranks. A fallback sweep avoids the cut when it does not visit rank zero. Show that, in the conditioned family, the tuple condition already guarantees the sweep condition.

Show that cutting at $j$ bijects this family with the successful linear preferences in which each row $(a_1,\ldots,a_s)$ satisfies $a_s+d\le a_1+m$. The inverse takes each linear position $r$ to $j+r$ modulo $m$. Under this correspondence every actual landing position is preserved in cut coordinates.

Quantify the effect by giving the count of the noncrossing family and comparing it with both the full conditioned circular count and the ordinary successful linear count. For an explicit finite formula, let $\pi$ run over permutations of the linear spots, viewed as landing orders. Before car $i$ parks in this order, let $O_i=\{\pi(k):1\le k<i\}$. Count the increasing rows $a=(a_1,\ldots,a_s)$ with gaps at least $d$ that satisfy either of these conditions.

- The row contains $\pi(i)$, and every row entry less than $\pi(i)$ belongs to $O_i$.
- Every entry of the row belongs to $O_i$, and $a_s\le\pi(i)$ with every position from $a_s$ through $\pi(i)-1$ in $O_i$.

Let $W_i(\pi)$ be the number of such rows and $W_i^{\mathrm{cut}}(\pi)$ be the number with the additional return-gap inequality $a_s+d\le a_1+m$. Show that the ordinary linear count is $L=\sum_\pi\prod_{i=1}^n W_i(\pi)$ and the noncrossing count is $B=\sum_\pi\prod_{i=1}^n W_i^{\mathrm{cut}}(\pi)$. The paper gives the full conditioned circular count $C=m^{n-1}\binom{m-sd+s-1}{s-1}^{\,n}$ when $m\ge sd$, and $C=0$ otherwise. The two comparisons are $C-B$ for the conditioned preferences discarded by the cut and $C-L$ for the difference from the ordinary linear model. In the example $n=3$, $s=2$, $d=1$, recover $C=432$ and $B=L=24$.

## Source or original work

Open Problem Two on page four of the preprint by Asma Recioui, Hacène Belbachir and Abdelhakim AitZai. The introduction and the two definitions in Section Two describe the models. Theorem One in Section Three gives the conditioned circular count.

## Definitions and assumptions

Let $n,s,d$ be positive integers and put $m=n+1$. There are $n$ cars in arrival order and $m$ circular spots labelled by $\mathbb Z/m\mathbb Z$. Each circular tuple consists of $s$ ordered choices with clockwise gaps $k_1,\ldots,k_{s-1}\ge d$ and $\sum_{t=1}^{s-1}k_t+d\le m$. The last inequality gives the return gap from the last choice to the first. The cars test their choices in order. If all choices are occupied, the car searches clockwise from its last choice for the first free spot. Every circular run parks all cars and leaves a unique vacancy $E$. Fix any circular spot $j$ and condition on $E=j$.

On the linear street the spots are $1,\ldots,n$. The choices in each tuple are increasing, with consecutive gaps at least $d$. The same priority rule applies, followed by a forward search from the last choice, stopping at the right endpoint of the street. A linear preference is successful when all cars park.

## Source attribution

Authors: Asma Recioui, Hacène Belbachir, Abdelhakim AitZai

Location: Section Five, Open Problem Two, page four

Recioui, Belbachir and AitZai posed the boundary question, proved the count with a prescribed circular vacancy, and reported the linear enumeration in the three-car example.

Previous manuscript commit: `cbf24fee7477be31b9124bf5d9553cdfaaec8e8c`

## 中文题面

刻画在空位为 $j$ 的圆周配置中，有序选择元组和停车轨迹都不跨越 $j$ 的配置。沿 $j$ 切开圆周，将 $j$ 编为零，并沿顺时针方向把其余车位依次编为 $1,\ldots,n$。若一个元组的各选择编号均为正且严格递增，则该元组不跨越切口。若从末选出发的补充搜索没有经过零号位，则该搜索不跨越切口。证明在指定空位的配置中，元组条件已经保证搜索条件。

证明沿 $j$ 切开给出上述配置与一类成功线形配置的双射，其中每辆车的元组 $(a_1,\ldots,a_s)$ 都满足 $a_s+d\le a_1+m$。逆映射把线形车位 $r$ 送到模 $m$ 的 $j+r$。在切开后的编号中，这一对应保持每辆车的实际停车位置。

求不跨越切口的配置数，并将其与指定空位的全体圆周配置数、通常的成功线形配置数比较。为给出显式有限求和式，令 $\pi$ 遍历线形车位的排列，将其视为各车停车位置的顺序。记第 $i$ 辆车停车前的占用集合为 $O_i=\{\pi(k):1\le k<i\}$。对每辆车，计数相邻间距至少为 $d$ 且满足下列任一条件的递增元组 $a=(a_1,\ldots,a_s)$。

- 元组含有 $\pi(i)$，并且所有小于 $\pi(i)$ 的元组元素都属于 $O_i$。
- 元组的全部元素都属于 $O_i$，且 $a_s\le\pi(i)$，从 $a_s$ 到 $\pi(i)-1$ 的所有车位都属于 $O_i$。

记这种元组的数目为 $W_i(\pi)$，再记其中满足回程间距不等式 $a_s+d\le a_1+m$ 的元组数为 $W_i^{\mathrm{cut}}(\pi)$。证明通常的线形配置数为 $L=\sum_\pi\prod_{i=1}^n W_i(\pi)$，不跨越切口的配置数为 $B=\sum_\pi\prod_{i=1}^n W_i^{\mathrm{cut}}(\pi)$。由论文的计数，当 $m\ge sd$ 时，指定空位的全体圆周配置数为 $C=m^{n-1}\binom{m-sd+s-1}{s-1}^{\,n}$，其余情形下 $C=0$。因此 $C-B$ 是切开时排除的圆周配置数，$C-L$ 是与通常的线形模型的计数之差。对论文中的 $n=3$、$s=2$、$d=1$，复核 $C=432$ 及 $B=L=24$。

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

# Lean4Human Proof Workspace

**English** · [简体中文](#简体中文)

Use this template to host one mathematical proposition `P`. The target registry starts empty. A maintainer registers the source, its exact location and the Lean statement. Contributors can then submit a proof of either `P` or `¬ P`. To see which versions of the Books template and the Mathesis layer are installed, run `./tbook template status` from the repository root.

Browse the Lean4Human problem catalog. [English catalog](https://lean4human.org/en/problems) · [简体中文题库](https://lean4human.org/zh/problems)

## Set up a workspace

The template already contains the proof workflows and pinned Lean environment. If you used **Use this template** to create a repository, bind the empty registry and both tool configuration files to its repository name before registering a target. Then check the installed layout from the repository root. [Instance setup](PROJECT.md#merge-rules-for-proof-prs) · [How to register a proposition](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

The layout check reads `lean/targets.json`. With an empty registry, it reports `workspace-installed` and `research_ready: false`. Proof submissions open once the maintainer registers the target and marks it ready. The proposition is undecided while there is no verified solution, including after a failed build. A verified proof of the proposition gives `proved`. A verified proof of its negation gives `disproved`.

A proof can opt into the official trureturing library. The proof workflow resolves the version requested in the solution. [Choose an upstream version](lean/PROOF_SUBMISSION.md#use-a-theorem-from-trureturing)

## Try the examples

- Copy the Mathesis LaTeX manuscript to your writing directory and supply your authors, statement and references. [Sample manuscript](docs/layer-mathesis/manuscript/note.tex)
- With Lean installed, run `lake exe cache get && lake build Solution` inside `lean/demo/` to compile a proof of the binomial square identity for all integers. The demo is a standalone practice exercise. [Demo statement](lean/demo/Target.lean) · [Worked proof](lean/demo/Solution.lean)

## Submit a proof

1. Find the ready target ID and source location in `lean/targets.json`. Read the exact proposition in `lean/targets/<id>/Target.lean`.
2. To prepare a local editor workspace, run `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` from the repository root, using the registered ID.
3. Import `Target` in `lean/proofs/<id>/Solution.lean`. To prove the proposition, declare `wishpool_solution : wishpool_target_prop`. To disprove it, declare `wishpool_disproof : ¬ wishpool_target_prop`. If you have a counterexample, use it to derive the negation in Lean. Place any helper modules under `lean/proofs/<id>/Modules/`.
4. Enable Actions in your fork and push the branch containing your solution and helpers. In your fork’s Actions tab, open the **Paper target contribution** run for the commit you pushed and check the **Fork proof precheck** job. Once it passes for your latest commit, open a pull request against `main`. If you opened one early, close it and open a new PR from the same branch. You can also reopen the original PR to keep its discussion. Read **Mathesis paper proof** on the current PR commit. Open the linked run to see the original proof receipt. In a Lean4Human topic, the portal records whether Lean verified the proposition or its negation.

For a worked submission and the repository's branch and PR conventions, see the [proof submission guide](lean/PROOF_SUBMISSION.md) and [contributing guide](PROJECT.md#contributing). Contributors confirm CC BY 4.0 for original proof contributions in the PR body. [Content contribution terms](PROJECT.md#content-contribution-terms)

In a Lean4Human topic repository, the first verified proof or disproof merged into protected `main` settles the proposition. Lean4Human permanently records the author's GitHub identity in its ledger using the account's immutable numeric ID, and the author becomes the topic maintainer. After that merge, only the first author or users with write, maintain, or admin access to the topic repository may submit CI-verified updates. Lean4Human automatically closes PRs targeting `main` from other authors. [Attribution and merge rules](https://github.com/the-omega-institute/lean4human/issues/133)

Learn how Lean4Human verifies and credits proofs, and see who contributed the first accepted solutions. [Lean4Human Story](https://lean4human.org/en/story) · [Community Honors Leaderboard](https://lean4human.org/en/leaderboard)

Link the GitHub account you use to submit proofs to see your first accepted solutions and later verified PRs under **My verified solutions**. [Account](https://lean4human.org/en/account)

To correct credit for a proof or disproof, select **Report an attribution error on GitHub (public)** on its problem page.

In the A008365 example, the maintainer registered Detlefs's conjecture and a contributor used 17 as a counterexample. The solution-only PR received a `disproved` receipt. GitHub blocked a separate PR that also changed the target. [Registered proposition](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [Verified disproof](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [Rejected target change](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)

## 简体中文

[English](#lean4human-proof-workspace) · **简体中文**

这个模板为每个下游项目接收一个命题 `P`。模板自带空的目标登记表。创建项目后，维护者提交命题原文、出处和 Lean 陈述，贡献者可以用 Lean 证明 `P` 或 `¬ P`。克隆后，在仓库根目录用 `./tbook template status` 查看书库和 Mathesis 两层的安装状态。

可在 Lean4Human 题库浏览命题。[简体中文题库](https://lean4human.org/zh/problems) · [English catalog](https://lean4human.org/en/problems)

### 初始化与本地检查

模板已包含证明工作流和固定版本的 Lean 环境。手动从模板建仓后，先将空的命题登记表和两份工具配置绑定到新仓，再从仓库根目录检查布局。[实例初始化](PROJECT.md#命题-pr-的合并规则) · [命题准备指南](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

布局检查读取 `lean/targets.json`。登记表为空时，安装报告为 `workspace-installed`、`research_ready: false`。维护者登记并开放唯一命题后才接受证明。登记后，解答可以暂空，结论为待定。Lean 验证原命题后记为成立（`proved`），验证同一命题的否定后记为不成立（`disproved`）。编译失败时仍为待定。

解答可以按需启用 trureturing 官方库。证明工作流在验证本次提交时解析解答指定的版本。[选择上游版本](lean/PROOF_SUBMISSION.md#使用-trureturing-定理)

### 本地样稿与 Lean demo

- `docs/layer-mathesis/manuscript/note.tex` 是 Mathesis 的 LaTeX 样稿。复制到自己的写作目录，填写实际作者、陈述和参考文献。
- `lean/demo/` 是初始化安装的独立 Lean 练习。已安装 Lean 的贡献者可以在该目录运行 `lake exe cache get && lake build Solution`，编译对任意整数成立的完全平方公式。这个练习的命题与解答只用于演示。[命题](lean/demo/Target.lean) · [解答](lean/demo/Solution.lean)

### 提交证明

1. 从 `lean/targets.json` 找到已开放的命题 ID 与原文定位，并阅读 `lean/targets/<id>/Target.lean`。
2. 可在仓库根目录运行 `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` 生成供编辑器使用的 Lake 工作区。将 `<id>` 换成登记表中的 ID。
3. 在 `lean/proofs/<id>/Solution.lean` 导入 `Target`，选择一个方向。证明原命题时声明 `wishpool_solution : wishpool_target_prop`，否证时声明 `wishpool_disproof : ¬ wishpool_target_prop`。给出反例时，用它推出原命题的否定。需要辅助模块时放在 `lean/proofs/<id>/Modules/`。
4. 在自己的 fork 启用 Actions，推送只包含解答及辅助模块的分支。在 fork 的 Actions 页面打开本次提交的 **Paper target contribution** 运行，确认最新提交的 **Fork proof precheck** 通过后，向题仓的 `main` 发起 PR。如果已经提前开了 PR，关闭后从同一分支新开一个即可。想保留讨论，也可以重新打开原 PR。查看当前提交的 **Mathesis paper proof** 检查结果。打开对应运行可查看原始回执。在 Lean4Human 题仓中，门户记录 Lean 验证的是原命题还是其否定。

具体示例见 [Mathesis 解答提交指南](lean/PROOF_SUBMISSION.md)。提交人在 PR 正文确认对原创证明贡献采用 CC BY 4.0。[内容共创协议](PROJECT.md#内容共创协议) · [贡献与协作规范](CONTRIBUTING.md)

在 Lean4Human 题仓中，首个通过验证并合入受保护 `main` 分支的证明或否证确定命题的结论。Lean4Human 用作者 GitHub 账号不可变的数字 ID 将其身份永久记入账本，作者成为题仓维护者。此后，只有首证作者或拥有该题仓 `write`、`maintain` 或 `admin` 权限的用户可以提交经 CI 验证的更新。Lean4Human 会自动关闭其他作者发往 `main` 的 PR。[署名与合并规则](https://github.com/the-omega-institute/lean4human/issues/133)

了解 Lean4Human 如何核验证明和记录署名，也可以查看首证贡献者。[Lean4Human 的故事](https://lean4human.org/zh/story) · [社区荣誉榜](https://lean4human.org/zh/leaderboard)

绑定提交证明时使用的 GitHub 账户，即可在「我的已验证解答」中查看获接纳的首解和后续通过验证的 PR。[用户中心](https://lean4human.org/zh/account)

如需更正证明或否证的署名，请在对应题页选择「向 GitHub 公开反馈署名错误」。

A008365 示例先固定 Detlefs 猜想，再用 17 构造反例。只提交解答的 PR 得到了 `disproved` 回执；另一条 PR 同时改动了目标文件，GitHub 阻止了合并。[登记命题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [提交否证](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [拒绝改题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)
