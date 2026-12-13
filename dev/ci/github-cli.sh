#!/bin/bash
# Reuse the UTC cutoff from the Cargo/npm resolution and include asset updates.
set -euo pipefail
cutoff=$(jq -r '.cutoff | sub("\\+00:00$";"Z")' resolution.json)
asset=$(gh api repos/cli/cli/releases | jq -ce --arg limit "$cutoff" '
    [ .[] | select(.draft == false and .prerelease == false and .published_at <= $limit)
      | select(.tag_name | test("^v[0-9]+[.][0-9]+[.][0-9]+$"))
      | . as $r | .assets[]
      | select(.name == ("gh_" + ($r.tag_name | ltrimstr("v")) + "_linux_amd64.deb"))
      | select(.updated_at <= $limit and .state == "uploaded")
      | {tag:$r.tag_name, name, digest, updated_at} ] | first')
tag=$(jq -r .tag <<<"$asset")
name=$(jq -r .name <<<"$asset")
hash=$(jq -r .digest <<<"$asset")
[[ "$hash" =~ ^sha256:[a-f0-9]{64}$ ]]
gh release download "$tag" --repo cli/cli --pattern "$name" --output gh.deb
echo "${hash#sha256:}  gh.deb" > gh.sha256
sha256sum --check gh.sha256
jq --argjson asset "$asset" '.github_cli = $asset' resolution.json >resolution.next
mv resolution.next resolution.json
echo "Verified $name"
