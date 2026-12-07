// Local dependency URLs fingerprinted by the site generator.
import { DeclarationDataCenter } from "./declaration-data.asset-f6654c96a1e9d6c42b98.js";

fillImportedBy();

async function fillImportedBy() {
  if (typeof(MODULE_NAME) == "undefined") {
    return;
  }
  const dataCenter = await DeclarationDataCenter.init();
  const moduleName = MODULE_NAME;
  const importedByList = document.querySelector(".imported-by-list");
  const importedBy = dataCenter.moduleImportedBy(moduleName);
  var innerHTML = "";
  for(var module of importedBy) {
    const moduleLink = dataCenter.moduleNameToLink(module);
    innerHTML += `<li><a href="${SITE_ROOT}${moduleLink}">${module}</a></li>`
  }
  importedByList.innerHTML = innerHTML;
}
