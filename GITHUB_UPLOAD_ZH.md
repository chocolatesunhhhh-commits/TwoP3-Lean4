# GitHub 上传步骤（Windows）

日期：2026-12-22

交付压缩包：`TwoP3_Lean4_GitHub.zip`。推荐仓库名：`TwoP3-Lean4`。

本说明介绍如何将完整 Lean 工程上传到 GitHub。上传源码本身不会自动运行 Lean；编译与定理依赖核验请按项目的 `README.md` 操作。

## 一、先解压，找到正确的项目目录

1. 下载压缩包，右键选择“全部解压缩”。
2. 打开解压后的 `TwoP3_Lean4` 文件夹。如果 Windows 又在外面套了一层同名文件夹，继续进入，直到直接看到 `lakefile.toml`、`lean-toolchain` 和 `README.md`。
3. 上传时使用这一层的文件和文件夹。不要将外层 `TwoP3_Lean4` 文件夹整体套进仓库，也不要仅上传 ZIP 来代替源码。

工程共有 **132 个 `.lean` 源文件**：根目录的 `TwoP3Formal.lean`，以及 `TwoP3Formal` 文件夹内的 131 个文件。GitHub 网页每次最多上传 100 个文件，因此下面分三批上传，中间建立一次模块目录。

## 二、创建 GitHub 仓库

1. 登录 GitHub，打开 <https://github.com/new>。
2. `Owner` 选择自己的账号。
3. `Repository name` 填写 `TwoP3-Lean4`。
4. `Description` 可填写：

   > Lean 4 formalization of the structural and coloring theorems for odd-hole-free graphs with no induced complement of 2P3.

5. 选择可见性。若希望审稿人直接打开链接、不需要账号邀请，选择 **Public**；若选择 **Private**，需要邀请有 GitHub 账号的审稿人或其他读者后，他们才能访问。
6. 不勾选自动创建 README；`.gitignore` 和 License 也选择不自动添加。使用压缩包中已有的项目文件即可。
7. 点击 **Create repository**。

## 三、第一批：上传根文件和 scripts 文件夹

1. 新仓库页面点击 **uploading an existing file**。已有文件的仓库则点击 **Add file → Upload files**。
2. 在 Windows 文件资源管理器中打开前面找到的项目目录，选择根目录的所有文件以及 `scripts` 文件夹，**暂时不要选择 `TwoP3Formal` 文件夹**。
3. 将所选内容拖到 GitHub 上传区域。根目录的 `TwoP3Formal.lean` 是一个文件，应当在这一批上传。
4. 等待文件列表加载完成。确认 `lakefile.toml` 等文件前面没有多余的 `TwoP3_Lean4/` 路径，脚本则显示在 `scripts/` 下。
5. 提交说明可填写 `Add project configuration and documentation`，点击 **Commit changes** 完成提交。若界面要求选择分支，新建仓库可直接提交到默认分支 `main`。

根目录的 `.gitignore`、`.gitattributes` 等点号开头的文件若包含在交付包中，也一起上传。若资源管理器隐藏了这些文件，可在“查看 → 显示”中开启“隐藏的项目”。

## 四、建立 TwoP3Formal 目录：创建其中一个真实源文件

GitHub 网页通过带路径的文件名建立目录。这里使用工程中已有的真实源文件，不需要创建占位文件。

1. 回到仓库主页，点击 **Add file → Create new file**。
2. 在文件名框输入完整路径：

   ```text
   TwoP3Formal/AcceptedSPGT.lean
   ```

3. 在本地解压目录中进入 `TwoP3Formal` 文件夹，用记事本打开 `AcceptedSPGT.lean`。
4. 在记事本中按 **Ctrl+A**，再按 **Ctrl+C**；回到 GitHub 的代码编辑区域，按 **Ctrl+V**，粘贴整个文件。不要改动内容，也不要添加 Markdown 代码框。
5. 提交说明可填写 `Add accepted SPGT input`，点击 **Commit changes** 完成提交。
6. 返回仓库主页，点击刚出现的 **TwoP3Formal** 文件夹。后面两批都在网页的这个文件夹中上传。

## 五、第二、三批：上传余下 130 个模块

### 第二批：80 个文件

1. 确认 GitHub 页面当前位于仓库中的 **TwoP3Formal** 文件夹，再点击 **Add file → Upload files**。
2. 在本地也打开 `TwoP3Formal` 文件夹，按“名称”升序排列。
3. 单击 `AdjacentTypeExclusion.lean`，按住 **Shift**，再单击 `NoTailPatternCommon.lean`。应选中从首文件到尾文件的 **80 个文件**。
4. 把这 80 个文件拖入 GitHub 上传区域。不要拖入它们外面的文件夹；不要再选 `AcceptedSPGT.lean`。
5. 等待上传列表加载完成，提交说明填写 `Add formalization modules part 1`，点击 **Commit changes**。

### 第三批：50 个文件

1. 再次确认 GitHub 当前位于 **TwoP3Formal** 文件夹，然后点击 **Add file → Upload files**。
2. 在本地按相同方式选中从 `NoTailPatternEven0.lean` 到 `YStability.lean` 的 **50 个文件**。
3. 将这些文件拖入上传区域，提交说明填写 `Add formalization modules part 2`，点击 **Commit changes**。

三次上传和一次创建文件的对应关系如下。

| 操作 | 上传或创建的内容 | 位置 |
| --- | --- | --- |
| 第一批上传 | 根目录全部文件及 `scripts` 文件夹 | 仓库根目录 |
| 创建真实文件 | `AcceptedSPGT.lean` | `TwoP3Formal/` |
| 第二批上传 | `AdjacentTypeExclusion.lean` 至 `NoTailPatternCommon.lean`，共 80 个 | `TwoP3Formal/` |
| 第三批上传 | `NoTailPatternEven0.lean` 至 `YStability.lean`，共 50 个 | `TwoP3Formal/` |

## 六、上传后核对并取得链接

回到仓库主页，确认以下内容直接出现在正确位置。

| 应看到的项目 | 正确位置 |
| --- | --- |
| `lakefile.toml`、`lean-toolchain`、`lake-manifest.json` | 仓库根目录 |
| `TwoP3Formal.lean` | 仓库根目录 |
| `README.md`、证明映射及交付清单等文档 | 仓库根目录 |
| `TwoP3Formal` 文件夹 | 仓库根目录，内部 131 个 `.lean` 文件 |
| `scripts` 文件夹 | 仓库根目录 |

加上根目录入口文件，Lean 源文件合计应为 **132 个**。可在 GitHub 点击 **Code → Download ZIP** 下载仓库副本，解压后在 Windows 资源管理器中进入 `TwoP3Formal`，查看或全选 `.lean` 文件以核对数量。

不要上传本地编译产生的 `.lake` 目录、依赖缓存和临时编译文件。交付包已经提供所需源码与配置。

核对后，复制仓库主页的地址即可，例如：

```text
https://github.com/你的用户名/TwoP3-Lean4
```

这就是可放进 response 或发给审稿人的项目链接。是否完成 Lean 编译，应以实际执行 `README.md` 中检查步骤的结果为准。

## 可选方法：使用 GitHub Desktop 一次上传完整工程

如果愿意安装 GitHub Desktop，可以省去网页分批上传。此方法从一个新的本地仓库开始；不要先按上文创建同名 GitHub 远程仓库。

1. 从 <https://desktop.github.com/> 安装 GitHub Desktop，打开后登录 GitHub 账号。
2. 点击 **File → New repository**，名称填写 `TwoP3-Lean4`，选择本地保存位置；不自动添加 README、License 等文件，然后点击 **Create repository**。
3. 点击 **Repository → Show in Explorer**，打开新建仓库所在目录。
4. 把解压工程中直接包含 `lakefile.toml` 那一层的**全部内容**复制到这个仓库目录。不要再套一层 `TwoP3_Lean4` 文件夹，保留 Desktop 创建的 `.git` 目录。
5. 返回 Desktop，在 **Changes** 中选中全部项目文件，`Summary` 填写 `Add Lean 4 formalization`，点击 **Commit to main**。若本地默认分支名称不同，按钮会显示相应分支名。
6. 点击 **Publish repository**。需要公开访问时取消勾选 **Keep this code private**，否则保留勾选；再点击 **Publish Repository** 完成发布。
7. 点击 **Repository → View on GitHub**，按上文第六节核对目录结构和文件数量，复制仓库链接。

## 官方说明

- 创建仓库：<https://docs.github.com/en/repositories/creating-and-managing-repositories/creating-a-new-repository>
- 网页上传文件、每次最多 100 个文件及单文件 25 MiB 限制：<https://docs.github.com/en/repositories/working-with-files/managing-files/adding-a-file-to-a-repository>
- GitHub Desktop 创建、提交与发布：<https://docs.github.com/en/desktop/overview/creating-your-first-repository-using-github-desktop>
