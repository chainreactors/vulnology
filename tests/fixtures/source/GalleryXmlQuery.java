import java.util.ArrayList;
import java.util.List;
import javax.xml.namespace.QName;
import javax.xml.xpath.XPathConstants;
import javax.xml.xpath.XPathFactory;
import org.basex.core.Context;
import org.basex.query.QueryProcessor;
import org.basex.query.value.node.DBNode;
import org.w3c.dom.NodeList;

public class GalleryXmlQuery {
    static List<String> xpath(DBNode catalog, String tone) throws Exception {
        var parser = XPathFactory.newDefaultInstance().newXPath();
        parser.setXPathVariableResolver(name -> new QName("tone").equals(name) ? tone : null);
        var read = parser.compile("/catalog/title[@tone=$tone]/text()");
        var nodes = (NodeList) read.evaluate(catalog.toJava(), XPathConstants.NODESET);
        var titles = new ArrayList<String>();
        for (int i = 0; i < nodes.getLength(); i++) {
            titles.add(nodes.item(i).getNodeValue());
        }
        return titles;
    }

    static List<String> xquery(DBNode catalog, Context database, String tone) throws Exception {
        String expression = "declare variable $tone external; /catalog/title[@tone=$tone]/string()";
        try (var read = new QueryProcessor(expression, database)) {
            read.context(catalog);
            read.variable("tone", tone);
            var titles = new ArrayList<String>();
            for (var item : read.value()) {
                titles.add((String) item.toJava());
            }
            return titles;
        }
    }
}
